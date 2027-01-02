module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import ProverAsm.Layout.FillJob.Keccak.RowHead
public import ProverAsm.Layout.FillJob.Keccak.RowWin
public import ProverAsm.Layout.FillJob.Keccak.RowWinTab

/-!
# `KECCAK`'s rows: the windows and the two `memcpy`s

`SegChk`: a cut's walk has one leaf, at another cut of the row; `seg_step` is its step. `CpChk`: a cut's walk calls
`memcpy` from the frame to the frame and returns to a cut that takes the copied words as ghosts; `copy_step` is its
step. The input words (`inK`) and the output words (`outK`) are the windows' words the code stores (`winsOk`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff keep)
open ProverAsm.Keccak.X64.HashMany (callOkF callOk2_of_callOkF)
open LeanVM.Protocol.Verifier (flagSlot partBSlot partASlot inputWordWindows outputWordWindows inputWords outputWords)

@[expose] public section

/-- Lane `s` of row `j`'s state in the frame, the states from offset `b` of the frame region. -/
def laneS (b s : Nat) : Sym := .loadx 0 (b + 8 * s) (.bin .mul .W64 (.var 50) (.lit 200)) 8

/-- The input windows' slots: the flag word, the partial fills, the row's input lanes. -/
def winSl (s : Nat) : Sym :=
  if s = 52 then .var 1044 else if s = 53 then .var 1008 else if s = 54 then .var 1032 else laneS 3600 s

/-- The input words' windows and the output words', evaluated. -/
def inW : List (List LeanVM.Protocol.Verifier.Window) :=
  [[⟨52, 0, 1, 0⟩], [⟨52, 1, 1, 0⟩], [⟨52, 2, 1, 0⟩], [⟨52, 3, 1, 0⟩], [⟨52, 4, 1, 0⟩], [⟨52, 5, 1, 0⟩],
    [⟨52, 6, 1, 0⟩], [⟨52, 7, 1, 0⟩], [⟨52, 8, 1, 0⟩], [⟨52, 9, 1, 0⟩], [⟨52, 10, 1, 0⟩], [⟨52, 11, 1, 0⟩],
    [⟨52, 12, 1, 0⟩], [⟨5, 16, 48, 16⟩], [⟨10, 0, 16, 0⟩], [⟨5, 16, 48, 0⟩, ⟨6, 0, 16, 48⟩],
    [⟨6, 16, 48, 0⟩, ⟨7, 0, 16, 48⟩], [⟨7, 16, 32, 0⟩], [⟨7, 48, 16, 0⟩, ⟨8, 0, 48, 16⟩],
    [⟨8, 48, 16, 0⟩, ⟨9, 0, 48, 16⟩], [⟨9, 48, 16, 0⟩, ⟨10, 0, 16, 16⟩], [⟨53, 0, 16, 0⟩], [⟨53, 0, 32, 0⟩],
    [⟨53, 0, 48, 0⟩], [⟨54, 0, 16, 0⟩], [⟨54, 0, 32, 0⟩], [⟨54, 0, 48, 0⟩]]
def outW : List (List LeanVM.Protocol.Verifier.Window) :=
  [[⟨0, 0, 64, 0⟩], [⟨1, 0, 64, 0⟩], [⟨2, 0, 64, 0⟩], [⟨3, 0, 64, 0⟩], [⟨4, 0, 64, 0⟩], [⟨5, 0, 64, 0⟩],
    [⟨6, 0, 64, 0⟩], [⟨7, 0, 64, 0⟩], [⟨8, 0, 64, 0⟩], [⟨9, 0, 64, 0⟩], [⟨10, 0, 64, 0⟩], [⟨11, 0, 64, 0⟩],
    [⟨12, 0, 64, 0⟩], [⟨13, 0, 64, 0⟩], [⟨14, 0, 64, 0⟩], [⟨15, 0, 64, 0⟩], [⟨16, 0, 64, 0⟩], [⟨17, 0, 64, 0⟩],
    [⟨18, 0, 64, 0⟩], [⟨19, 0, 64, 0⟩], [⟨20, 0, 64, 0⟩], [⟨21, 0, 64, 0⟩], [⟨22, 0, 64, 0⟩], [⟨23, 0, 64, 0⟩],
    [⟨24, 0, 64, 0⟩], [⟨2, 0, 32, 0⟩], [⟨0, 0, 16, 48⟩], [⟨0, 0, 32, 32⟩], [⟨0, 0, 48, 16⟩],
    [⟨0, 16, 48, 0⟩, ⟨1, 0, 16, 48⟩], [⟨0, 32, 32, 0⟩, ⟨1, 0, 32, 32⟩], [⟨0, 48, 16, 0⟩, ⟨1, 0, 48, 16⟩],
    [⟨1, 16, 48, 0⟩, ⟨2, 0, 16, 48⟩], [⟨1, 32, 32, 0⟩, ⟨2, 0, 32, 32⟩], [⟨1, 48, 16, 0⟩, ⟨2, 0, 32, 16⟩],
    [⟨2, 16, 16, 0⟩]]

/-- The input words stored, and their values. -/
def inK (S : SState) : List (Sym × Val) := (List.range 27).map fun v => (stored S (1544 + 8 * v), .inp v)
def inOk (S : SState) : Bool := (List.range 27).all fun v =>
  winsOk winSl (inW.getD v []).reverse (stored S (1544 + 8 * v))

/-- The output words stored, and their values. -/
def outK (S : SState) : List (Sym × Val) := (List.range 36).map fun w => (stored S (1768 + 8 * w), .out w)
def outOk (S : SState) : Bool := (List.range 36).all fun w =>
  winsOk (laneS 10000) (outW.getD w []).reverse (stored S (1768 + 8 * w))

/-- The table at the windows' first cut (after lookup 11), and at the windows' loops. -/
def winT0 : List (Nat × Val) := headT 12
def winT : List (Nat × Val) :=
  [(1044, .flag), (1056, .gw 0), (115, .gw 1), (113, .gw 2), (1052, .gw 3), (1028, .gw 4), (1016, .gw 5),
    (1012, .gw 6), (1024, .gw 7), (1072, .gw 8), (1020, .gw 9), (1068, .gw 10), (111, .gw 11), (1048, .placed 0),
    (1008, .placed 1), (1032, .placed 2), (1096, .placed 3), (1092, .fill)]

/-- The table at the output windows' loop. -/
def winT1 : List (Nat × Val) := winT ++ inT

/-- No more expressions, no check. -/
def noK (_ : SState) : List (Sym × Val) := []
def zK (_ : SState) : List (Sym × Val) := [(.lit 0, .zero)]
def okT (_ : SState) : Bool := true

/-- **A walk of one leaf, at `B`**, whose table `T` the known expressions `K` give. -/
def segLeaf (A B : Cut2) (K : List (Sym × Val)) (T : List (Nat × Val)) (l : Leaf) : Bool :=
  rowCut A && rowCut B && Nat.ble B.rs.length 25 && l.stop == .at B.i && rowEdgeOk (kσ A B l.S) A B l.S &&
    valsOk (kσ A B l.S) K T

/-- **A cut's walk to `B`** passes, with the constants `ws` known, the expressions `rx` of the leaf's state checked by
`ok`. -/
def SegChk (A B : Cut2) (ws : List Write) (T T' : List (Nat × Val)) (r : List (Sym × Val)) (rx : SState →
    List (Sym × Val))
    (ok : SState → Bool) : Prop :=
  ∃ l, run code jt cuts A.i (withKn A.S ws) = some [l] ∧ cstOk ws = true ∧ ok l.S = true ∧
    segLeaf A B (known T (rx l.S ++ r)) T' l = true

theorem SegChk.nil {A B : Cut2} {T T' : List (Nat × Val)} {r : List (Sym × Val)} {rx : SState → List (Sym × Val)}
    {ok : SState → Bool} {l : Leaf} (hw : run code jt cuts A.i A.S = some [l])
    (h : (ok l.S && segLeaf A B (known T (rx l.S ++ r)) T' l) = true) : SegChk A B [] T T' r rx ok := by
  simp only [Bool.and_eq_true] at h
  refine ⟨l, ?_, rfl, h.1, h.2⟩
  rw [show withKn A.S [] = A.S by simp only [withKn, List.append_nil]]
  exact hw

theorem SegChk.win {A B : Cut2} {T T' : List (Nat × Val)} {r : List (Sym × Val)} {rx : SState → List (Sym × Val)}
    {ok : SState → Bool} {l : Leaf} (hw : run code jt cuts A.i (withWin A.S) = some [l])
    (h : (ok l.S && segLeaf A B (known T (rx l.S ++ r)) T' l) = true) : SegChk A B winWs T T' r rx ok := by
  simp only [Bool.and_eq_true] at h
  exact ⟨l, hw, winWs_ok, h.1, h.2⟩

/-- A word the source of a copy holds after the leaf `S`: stored there, or a word of the cut no store meets. -/
def srcOk (A : Cut2) (K : List (Sym × Val)) (S : SState) (o : Nat) (v : Val) : Bool :=
  Nat.ble (o + 8) (frameSize + 8) &&
    ((offWs S.mem 0 o 8 && A.words.any fun w => Nat.beq w.r 0 && Nat.beq w.off o && Nat.beq w.n 8 && K.contains
    (w.v, v)) ||
      match firstOverlap 0 o 8 S.mem with
      | some w => Nat.beq w.off o && Nat.beq w.n 8 && K.contains (w.v, v)
      | none => false)

/-- The ghosts of the words copied: words `0 … m - 1` at offset `o` of the frame region, ghosts from `x`. -/
def cpM (o m x : Nat) : List (Nat × Nat × Nat) := (List.range m).map fun i => (0, o + 8 * i, x + i)

/-- **A walk to `memcpy`'s call** passes: `8 m` bytes from `os` to `o` (offsets from RSP), the words' ghosts from `x`.
-/
def cpLeaf (A B : Cut2) (K : List (Sym × Val)) (T : List (Nat × Val)) (o os m x : Nat) (l : Leaf) : Bool :=
  let σ := mkσ edgeCap ((List.range m).map (x + ·)) A B l.S
  rowCut A && rowCut B && shape.IsCut (bare B) && Nat.ble B.rs.length 25 && l.stop == .callAt (.load 6 0 8) B.i &&
    Nat.beq A.ret B.i && callOkF σ [] (cpM (o + 8) m x) A (bare B) 25 l.S dirtyAll [(0, o + 8, o + 8 + 8 * m)] [] &&
    svKeep σ rKeep && alOk ((List.range m).map (x + ·)) σ A B && bdOk ((List.range m).map (x + ·)) σ A B &&
    shape.frameOkF true l.S && writesWithin l.S [(0, 0, 3600)] &&
    l.S.reg .rdi == some (.ptr 0 ((o + 8 : Nat) : Int)) && l.S.reg .rsi == some (.ptr 0 ((os + 8 : Nat) : Int)) &&
    l.S.reg .rdx == some (.lit (8 * m)) && l.S.reg .rsp == some (.ptr 0 0) &&
    T.all fun p => if Nat.ble x p.1 && Nat.blt p.1 (x + m) then srcOk A K l.S (os + 8 + 8 * (p.1 - x)) p.2
      else K.contains (sv σ p.1, p.2)

/-- `cpLeaf` of a cut's walk. -/
def CpChk (A B : Cut2) (ws : List Write) (T T' : List (Nat × Val)) (r : List (Sym × Val)) (rx : SState →
    List (Sym × Val))
    (ok : SState → Bool) (o os m x : Nat) : Prop :=
  ∃ l, run code jt cuts A.i (withKn A.S ws) = some [l] ∧ cstOk ws = true ∧ ok l.S = true ∧
    cpLeaf A B (known T (rx l.S ++ r)) T' o os m x l = true

theorem CpChk.nil {A B : Cut2} {T T' : List (Nat × Val)} {r : List (Sym × Val)} {rx : SState → List (Sym × Val)}
    {ok : SState → Bool} {o os m x : Nat} {l : Leaf} (hw : run code jt cuts A.i A.S = some [l])
    (h : (ok l.S && cpLeaf A B (known T (rx l.S ++ r)) T' o os m x l) = true) : CpChk A B [] T T' r rx ok o os m x := by
  simp only [Bool.and_eq_true] at h
  refine ⟨l, ?_, rfl, h.1, h.2⟩
  rw [show withKn A.S [] = A.S by simp only [withKn, List.append_nil]]
  exact hw

theorem CpChk.win {A B : Cut2} {T T' : List (Nat × Val)} {r : List (Sym × Val)} {rx : SState → List (Sym × Val)}
    {ok : SState → Bool} {o os m x : Nat} {l : Leaf} (hw : run code jt cuts A.i (withWin A.S) = some [l])
    (h : (ok l.S && cpLeaf A B (known T (rx l.S ++ r)) T' o os m x l) = true) :
    CpChk A B winWs T T' r rx ok o os m x := by
  simp only [Bool.and_eq_true] at h
  exact ⟨l, hw, winWs_ok, h.1, h.2⟩

/-- The rows' words `memcpy` copies past `bytecode_read`: `25` zero words and the output words, at ghosts `1242 + i`.
-/
def tailT : List (Nat × Val) := (List.range 61).map fun i => (1242 + i, if i < 25 then .zero else .out (i - 25))

/-- The table past that copy. -/
def c3T : List (Nat × Val) := lastT2 ++ [(101, .gw 12)] ++ inT ++ tailT

/-- A step between two cuts of a row. -/
def SegTo [Host] (J : Job) (k : Nat) (B : Cut2) (T : List (Nat × Val)) (g : Nat → BitVec 64) (st' : MachineState) :
    Prop :=
  ∃ g', g' 50 = g 50 ∧ At2 k J.m0 8 J.Out H0 B (LkAt J 0 T noF .N) g' st'

end

public section

section
variable [Host] {k : Nat} {J : Job}

/-- **A lane of a row's state**, loaded at a cut. -/
theorem laneS_eval {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hj : j < 32) (h50 : g 50 = BitVec.ofNat 64 j)
    {b s : Nat} (hs : s < 25) {x : LeanVM.Semantics.KeccakState} (h : J.StAt st.data (b + 200 * j) x) :
    (laneS (b + 8) s).eval (A.envAt k g st.data) = (LeanVM.Semantics.Keccak.lane x s).toBitVec := by
  have hm : (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 200)).toNat = 200 * j := by
    rw [h50, mul64', ← BitVec.ofNat_mul, BitVec.toNat_ofNat]
    omega
  show (A.envAt k g st.data).load 0 (b + 8 + 8 * s + (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 200)).toNat) 8 = _
  rw [hm]
  refine load8_of_bytes fun u hu => ?_
  have h1 := h (8 * s + u) (by rw [lanesBytes_length]; omega)
  rw [← List.getElem?_eq_getElem, lanesBytes_get? _ hs hu, add_off] at h1
  rw [Env.base_eq (frame_region hcA.k hA st.data),
    show b + 8 + 8 * s + 200 * j + u = b + 200 * j + (8 * s + u) + 8 by omega, frag_off]
  refine h1.trans ?_
  simp [LeanVM.Semantics.Keccak.lane, hs]

omit [Host] in
theorem inW_eq : ∀ v < 27, inputWordWindows v = inW.getD v [] ∧
    ∀ w ∈ inW.getD v [], w.slot < 25 ∨ w.slot = 52 ∨ w.slot = 53 ∨ w.slot = 54 := by decide +kernel

omit [Host] in
theorem outW_eq : ∀ v < 36, outputWordWindows v = outW.getD v [] ∧ ∀ w ∈ outW.getD v [], w.slot < 25 := by
  decide +kernel

omit [Host] in
theorem slots_eq : flagSlot = 52 ∧ partBSlot = 53 ∧ partASlot = 54 := by decide +kernel

/-- **The input words the code stores.** -/
theorem inK_eval {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hR : RowIn J j g st.data)
    (hT : Vals J j winT g) {S : SState} (h : inOk S = true) :
    ∀ p ∈ inK S, p.1.eval (A.envAt k g st.data) = J.val j p.2 := by
  intro p hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  have hv' : v < 27 := List.mem_range.mp hv
  have h := List.all_eq_true.mp h v hv
  obtain ⟨hwv, hsl⟩ := inW_eq v hv'
  obtain ⟨sf, sb, sa⟩ := slots_eq
  have hl := hR.lanes j (Nat.lt_of_lt_of_eq hR.lt32 rfl)
  simp only [hR.hj, ↓reduceIte] at hl
  refine (winsOk_eval (slots := fun s => if s = flagSlot then (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2).lane
    else if s = partBSlot then (J.kr j).placed.getD 1 0 else if s = partASlot then (J.kr j).placed.getD 2 0
    else LeanVM.Semantics.Keccak.lane (J.inp j) s) h fun w hw => ?_).trans ?_
  · have hs := hsl w (List.mem_reverse.mp hw)
    simp only [sf, sb, sa]
    unfold winSl
    split
    · exact hT (1044, .flag) (by decide)
    split
    · exact hT (1008, .placed 1) (by decide)
    split
    · exact hT (1032, .placed 2) (by decide)
    · rename_i h1 h2 h3
      simp only [h1, h2, h3, or_false] at hs
      exact laneS_eval hcA hA hR.lt32 hR.row hs hl
  · rw [List.reverse_reverse, ← hwv]
    show _ = ((inputWords (J.inp j) (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2).lane
      ((J.kr j).placed.getD 1 0) ((J.kr j).placed.getD 2 0)).getD v 0).toBitVec
    unfold inputWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
      rw [show LeanVM.Protocol.Verifier.keccakInputWords = 27 from by decide +kernel]; exact hv')]
    rfl

/-- **The output words the code stores.** -/
theorem outK_eval {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hR : RowIn J j g st.data)
    {S : SState} (h : outOk S = true) : ∀ p ∈ outK S, p.1.eval (A.envAt k g st.data) = J.val j p.2 := by
  intro p hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  have hv' : v < 36 := List.mem_range.mp hv
  have h := List.all_eq_true.mp h v hv
  obtain ⟨hwv, hsl⟩ := outW_eq v hv'
  have hl := hR.outs j (Nat.lt_of_lt_of_eq hR.lt32 rfl)
  simp only [Job.outp, hR.hj, ↓reduceIte] at hl
  refine (winsOk_eval (slots := LeanVM.Semantics.Keccak.lane (LeanVM.Semantics.keccakF1600 (J.inp j))) h
    fun w hw => ?_).trans ?_
  · exact laneS_eval hcA hA hR.lt32 hR.row (hsl w (List.mem_reverse.mp hw)) hl
  · rw [List.reverse_reverse, ← hwv]
    show _ = ((outputWords (LeanVM.Semantics.keccakF1600 (J.inp j))).getD v 0).toBitVec
    unfold outputWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
      rw [show LeanVM.Protocol.Verifier.keccakOutputWords = 36 from by decide +kernel]; exact hv')]
    rfl

/-- **A step of one leaf within a row.** -/
theorem seg_step (hp : Placed code k) (hJ : Start J) {A B : Cut2} {ws : List Write} {i : Nat} {T T' : List (Nat × Val)}
    {X : Nat → (Nat → BitVec 64) → MachineData → Prop} {ph : Ph} {rx : SState → List (Sym × Val)} {ok : SState → Bool}
    (h : SegChk A B ws T T' (ph.res (.gw i)) rx ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A (LkAt J i T X ph) g st)
    (h25 : ph = .M ∨ ph = .N ∨ (∃ v, ph = .R v ∧ prodOk v = true) ∨
      ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8)))
    (hrx : ∀ j S, RCut A → RowIn J j g st.data → Vals J j T g → ok S = true → ∀ p ∈ rx S,
      p.1.eval (A.envAt k g st.data) = J.val j p.2) :
    Eventually (J.tr shape) (SegTo J k B T' g) st := by
  obtain ⟨l, hw, hws, hok, hseg⟩ := h
  obtain ⟨j, hR, hT, -, hF⟩ := hA.p
  simp only [segLeaf, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hseg
  obtain ⟨⟨⟨⟨⟨hcA, hcB⟩, hlen⟩, hstop⟩, hed⟩, hv⟩ := hseg
  have hcA : RCut A := hcA
  have hcB : RCut B := hcB
  have hK := known_eval hJ hcA hA hR hT (r := rx l.S ++ ph.res (.gw i)) fun p hp =>
    (List.mem_append.mp hp).elim (hrx j l.S hcA hR hT hok p) (ph_eval h25 hF p)
  refine walkKn hp hJ hcA hA hR.com hws hw ⟨by show l.stop.RetOk _ k; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hE := rowEdge (B := B) hJ hcA hA hR hm hed
  refine .done _ ⟨_, hE.keep 50 (by decide), look_to hJ hcA hcB hA hR hm hpc hK hed hv trivial (fun r hr b n hb => ?_)
    trivial⟩
  have := regions_lt (B := B.toCut) hb
  exact absurd (show r < B.rs.length from this) (by omega)

theorem word_bytes {d : DataMem} {a w : BitVec 64} (h : ∀ u < 8, d.get? (a + BitVec.ofNat 64 u) = some (Sym.byteOf w u))
    :
    word d a = w := by
  have hw : word d a = BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun i =>
      (d.get? (a + BitVec.ofNat 64 i)).getD 0)) := by
    unfold word
    rw [loadInt_of_get? d a 8 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by rw [h i hi]; rfl]
    rfl
  have hl : (Env.ofMachine ({ fsBase := 0, dmem := d } : MachineData) [(a, 8)]).load 0 0 8 = w :=
    load8_of_bytes fun u hu => by rw [Nat.zero_add]; exact h u hu
  rw [hw, ← hl]
  unfold Env.load
  simp only [Nat.zero_add]
  rfl

/-- **A word of a copy's source, or a column's**, after the leaf (`srcOk`). -/
theorem src_word {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} {K : List (Sym × Val)}
    (hK : ∀ p ∈ K, p.1.eval (A.envAt k g st.data) = J.val j p.2) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {o : Nat} {v : Val} (hs : srcOk A K S o v = true) :
    ∀ u < 8, d.dmem.get? (Fragment.fragBase J.m0 + BitVec.ofNat 64 (o + u)) = some (Sym.byteOf (J.val j v) u) := by
  intro u hu
  have hr := frame_region hcA.k hA st.data
  have hsz : shape.fs = frameSize + 8 := rfl
  simp only [srcOk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Nat.beq_eq,
    List.contains_iff_mem] at hs
  obtain ⟨hle, ⟨ho, w, hw', ⟨⟨h1, h2⟩, h3⟩, h4⟩ | hs⟩ := hs
  · have hs := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hr (by rw [hsz]; exact hle)
      (untouched_of_offWs ho) u hu
    rw [add_off] at hs
    have hk := hA.m.known w hw' u (by omega)
    rw [h1, h2, Env.base_eq hr, hK _ h4] at hk
    exact hs.trans hk
  · split at hs
    · rename_i w hw'
      simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at hs
      obtain ⟨⟨hoff, hn⟩, hv⟩ := hs
      rw [hm.mem 0 _ _ hr _ (by rw [hsz]; omega)]
      unfold memByte
      rw [findWrite_some hw' (by omega) (by omega) (by omega), hoff, Nat.add_sub_cancel_left]
      exact congrArg (fun x => some (Sym.byteOf x u)) (hK _ hv)
    · cases hs

/-- **`memcpy`'s call within a row**, from the frame to the frame, its words the next cut's ghosts. -/
theorem copy_step {Sm : Nat} (hmc : J.rt.budget ≤ Sm) (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J)
    {A B : Cut2} {ws : List Write} {i : Nat} {T T' : List (Nat × Val)}
    {X : Nat → (Nat → BitVec 64) → MachineData → Prop} {ph : Ph} {rx : SState → List (Sym × Val)} {ok : SState → Bool}
    {o os m x : Nat} (h : CpChk A B ws T T' (ph.res (.gw i)) rx ok o os m x) (hm0 : 0 < m) (hon : o + 8 * m ≤ 3592)
    (hosn : os + 8 * m ≤ 3592) (hap : os + 8 * m ≤ o ∨ o + 8 * m ≤ os) (hkp : ∀ p ∈ keep, p.1 + p.2 ≤ o ∨
    o + 8 * m ≤ p.1)
    (hxk : ∀ y ∈ rKeep, y < x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A (LkAt J i T X ph) g st)
    (h25 : ph = .M ∨ ph = .N ∨ (∃ v, ph = .R v ∧ prodOk v = true) ∨
      ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8)))
    (hrx : ∀ j S, RCut A → RowIn J j g st.data → Vals J j T g → ok S = true → ∀ p ∈ rx S,
      p.1.eval (A.envAt k g st.data) = J.val j p.2) :
    Eventually (J.tr shape) (SegTo J k B T' g) st := by
  obtain ⟨l, hw, hws, hok, hcp⟩ := h
  obtain ⟨j, hR, hT, -, hF⟩ := hA.p
  simp only [cpLeaf, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq] at hcp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hcb⟩, hlen⟩, hstop⟩, hret⟩, hcall⟩, hkeep⟩, hal⟩, hbd⟩, hf⟩, hww⟩, hrdi⟩, hrsi⟩,
      hrdx⟩,
    hrsp⟩, hT'⟩ := hcp
  have hcA : RCut A := hcA
  have hcB : RCut B := hcB
  have hK := known_eval hJ hcA hA hR hT (r := rx l.S ++ ph.res (.gw i)) fun p hp =>
    (List.mem_append.mp hp).elim (hrx j l.S hcA hR hT hok p) (ph_eval h25 hF p)
  set σ := mkσ edgeCap ((List.range m).map (x + ·)) A B l.S
  have hgn : ∀ (d : MachineData) y, y < x ∨ x + m ≤ y →
      gC σ [] (cpM (o + 8) m x) (A.envAt k g st.data) d y = gOf σ (A.envAt k g st.data) y := fun d y hy => by
    have : (cpM (o + 8) m x).find? (fun q => q.2.2 == y) = none := by
      refine List.find?_eq_none.mpr fun q hq => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hi
      simp only [beq_iff_eq]
      omega
    unfold gC
    rw [this]
    rfl
  have ek : ∀ d, ∀ y ∈ rKeep, gC σ [] (cpM (o + 8) m x) (A.envAt k g st.data) d y = g y := fun d y hy =>
    (hgn d y (.inl (hxk y hy))).trans (gOf_svKeep hkeep hy)
  refine walkKn hp hJ hcA hA hR.com hws hw ⟨by show l.stop.RetOk _ k; rw [hstop, ← hret]; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hr := frame_region hcA.k hA st.data
  have hsz : shape.fs = frameSize + 8 := rfl
  have hfs : frameSize = 51488 := rfl
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr]
    exact BitVec.add_zero _
  have hC1 : Common J g st1.data := common_leaf hJ hcA.k hA hR.com hm (Shape.frameOk_of_F hf) fun _ _ => rfl
  have hsrc : ∀ {o' v}, srcOk A (known T (rx l.S ++ ph.res (.gw i))) l.S o' v = true → ∀ u < 8,
      st1.data.dmem.get? (Fragment.fragBase J.m0 + BitVec.ofNat 64 (o' + u)) = some (Sym.byteOf (J.val j v) u) :=
    fun hs => src_word hcA hA hK hm hs
  refine (memcpy_call (B := bare B) (P' := LkAt J 0 T' noF .N) (σ := σ) (res := []) (resM := cpM (o + 8) m x) (p := 25)
    (o := o) (os := os) (n := 8 * m) hmc hSm hJ hcA.k hA (by rw [hcA.rs (by decide)]; rfl)
    ((hR.com.2.2 23 (by decide)).trans rfl) hR.com.2.1 hm hpc hrdi hrsi hrdx hrsp (by omega) (by omega) (by omega) hap
    (callOk2_of_callOkF hcall) hlen ?_ (fun _ q hq => absurd hq List.not_mem_nil)
    (fun _ q hq => absurd hq List.not_mem_nil) ?_).monoR fun st2 h2 => ?_
  · intro d a h
    have hB0 : (bare B).rs[0]? = some (17, frameSize + 8) := by
      show B.rs[0]? = _
      rw [hcB.rs (by decide)]; rfl
    have hA0 : A.rs[0]? = some (17, frameSize + 8) := by rw [hcA.rs (by decide)]; rfl
    rw [show (bare B).dirty = dirtyAll from isCut_dirty hcB.k]
    rw [show A.dirty = dirtyAll from isCut_dirty hcA.k] at h
    exact inLim_keep hA0 hB0 (ek d 17 (by decide)) (inLim_dirty0 (l := dirtyAll) (by omega) h fun _ hq => hq)
  · intro st2 _ hdf2 hcp hso
    have hnot : ∀ q, q < frameSize → (q < o ∨ o + 8 * m ≤ q) →
        ¬ (InRange (rspOf J.m0 + BitVec.ofNat 64 o) (8 * m) (rspOf J.m0 + BitVec.ofNat 64 q) ∨
          scratch st1.data Sm (rspOf J.m0 + BitVec.ofNat 64 q)) := fun q hq h => by
      rintro (h' | h')
      · have h9 := frame_off_toNat hJ (o := o) (by omega)
        have h9' := frame_off_toNat hJ hq
        have hb9 := (rspOf J.m0 + BitVec.ofNat 64 q).isLt
        have hfnw := hJ.pre.2.2.2.2.2.2.2.2.1
        unfold NoWrap at hfnw
        rw [show shape.frameSize = frameSize from rfl] at hfnw
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h9]; omega), h9, h9'] at h'
        omega
      · exact frame_not_scratch hJ hSm hrsp1 hq h'
    have hC2 : Common J (gC σ [] (cpM (o + 8) m x) (A.envAt k g st.data) st2.data) st2.data :=
      common_call hJ hSm hrsp1 hC1 (W := InRange (rspOf J.m0 + BitVec.ofNat 64 o) (8 * m)) (fun q hq => by
        have hfnw := hJ.frame_noWrap
        have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hJ.pre.2.2.2.2.1.1; have := hJ.s8; omega
        have h9 := frame_off_toNat hJ (o := o) (by omega)
        unfold NoWrap at hfnw
        unfold InFrameB
        rw [Fragment.fragBase_toNat h8] at hfnw
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h9]; omega), h9] at hq
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [Fragment.fragBase_toNat h8]; exact hfnw),
            Fragment.fragBase_toNat h8]
        omega)
        (keep_off hJ (by omega) hkp) hso (hdf2.trans hC1.2.1.symm) fun y hy =>
          ek _ y (List.mem_append_left _ (List.mem_cons_of_mem _ hy))
    refine ⟨j, hR.keep hC2 (ek _) fun q hq h3 => ?_, fun p hp' => ?_, trivial, trivial⟩
    · exact (hso _ (hnot q hq (.inr (by omega)))).trans (hi_same hJ hcA.k hA hm hww hq h3)
    · have h := List.all_eq_true.mp hT' p hp'
      split at h
      · rename_i hxx
        simp only [Nat.blt_eq] at hxx
        have hfind : (cpM (o + 8) m x).find? (fun q => q.2.2 == p.1) = some (0, o + 8 + 8 * (p.1 - x), p.1) := by
          have hmem : (0, o + 8 + 8 * (p.1 - x), p.1) ∈ cpM (o + 8) m x :=
            List.mem_map.mpr ⟨p.1 - x, List.mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' hxx.1]⟩
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
            (List.find?_isSome.mpr ⟨_, hmem, beq_iff_eq.mpr rfl⟩ : ((cpM (o + 8) m x).find? (·.2.2 == p.1)).isSome)
          rw [hq]
          have h1 := List.find?_some hq
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
          have h1 : x + i = p.1 := beq_iff_eq.mp h1
          simp only [← h1, Nat.add_sub_cancel_left]
        show gC σ [] (cpM (o + 8) m x) (A.envAt k g st.data) st2.data p.1 = _
        unfold gC
        rw [hfind]
        show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8 + 8 * (p.1 - x))) = _
        rw [Env.base_eq hr]
        refine word_bytes fun u hu => ?_
        rw [add_off, show o + 8 + 8 * (p.1 - x) + u = o + (8 * (p.1 - x) + u) + 8 by omega, frag_off,
          hcp _ (by omega), ← frag_off, show os + (8 * (p.1 - x) + u) + 8 = os + 8 + 8 * (p.1 - x) + u by omega]
        exact hsrc h u hu
      · rename_i hxx
        simp only [Nat.blt_eq] at hxx
        exact (hgn _ _ (by omega)).trans (hK (sv σ p.1, p.2) (List.contains_iff_mem.mp h))
  · obtain ⟨j', hR', -⟩ := h2.p
    have hab := al_bd (B := B) hJ hcA hcB hA hR'.com (ek _) (ex := (List.range m).map (x + ·)) (fun y hy => hgn _ y (by
      by_contra hc
      exact hy (List.mem_map.mpr ⟨y - x, List.mem_range.mpr (by omega), by omega⟩))) hR.ali hal hbd
    exact ⟨_, ek _ 50 (by decide), at_of_bare h2 hab.1 hab.2⟩

end

end

end ProverAsm.Layout.FillJob.Keccak
