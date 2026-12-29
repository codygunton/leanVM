module

public import ProverAsm.Layout.FillJob.Keccak.RowSeg
public import ProverAsm.Layout.FillJob.Keccak.RowEnter
public import ProverAsm.Layout.FillJob.Block.RowEnd

/-!
# `KECCAK`'s rows: the column stores

From the row's 137 words in the frame (`colL`), the code writes them to the row's slots of the buffer, column by
column: the first from `rC3`, four at each of `rS0` to `rS33`. `RowS J j m`: the row's facts with its first `m`
columns
written (`BufP`). `StChk`, `st_step`: a cut's stores up to the next cut. `LastChk`, `last_step`: the last four, to the
next row's head or the end.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows setRow keccakRow keccakBlock FillCtx Krow)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff)
open ProverAsm.Bus.X64.Coarsen (add64 eq64)
open LeanVM.Parameters (K)

@[expose] public section

/-- **Column `c` of a row**, in `keccakRow`'s order. -/
def colV (c : Nat) : Val :=
  if c < 2 then .gw c else if c = 2 then .flag else if c < 5 then .placed (c - 2) else if c < 15 then .gw (c - 3)
  else if c = 15 then .fill else if c = 16 then .placed 0 else if c = 17 then .placed 3 else if c < 43 then .zero
  else if c < 79 then .out (c - 43) else if c < 106 then .inp (c - 79) else if c < 136 then .gw (c - 93) else .gw 12

/-- The frame words of the row's columns from `m` on. -/
def colL (m : Nat) : List (Nat × Nat × Val) := (List.range (137 - m)).map fun i => (1800 + 8 * (m + i), 8, colV (m + i))

/-- The columns' words the stores' cuts name by ghosts, at offsets up to `2048`. -/
def wdK (L : List (Nat × Nat × Val)) : List (Sym × Val) :=
  (L.filter fun p => Nat.ble p.1 2048).map fun p => (.var (999 + p.1 / 8), p.2.2)

/-- `wdK`'s ghosts are the cut's words. -/
def wdOk (A : Cut2) (L : List (Nat × Nat × Val)) : Bool :=
  L.all fun p => Nat.beq p.2.1 8 && (!Nat.ble p.1 2048 ||
    A.words.any fun w => Nat.beq w.r 0 && Nat.beq w.off p.1 && Nat.beq w.n 8 && w.v == .var (999 + p.1 / 8))

/-- The known expressions at the stores: the table's ghosts and the frame words. -/
def kn0 (T : List (Nat × Val)) (L : List (Nat × Nat × Val)) : List (Sym × Val) :=
  T.map (fun p => (.var p.1, p.2)) ++ frK L ++ wdK L

/-- **Columns `m` to `m + vs.length - 1` of the row are stored**, their values `vs` known; nothing else of the frame
past its scratch is written. -/
def stOk (K : List (Sym × Val)) (m : Nat) (vs : List Sym) (S : SState) : Bool :=
  Nat.ble (m + vs.length) 137 && shape.frameOkF false S &&
    writesWithin S [(0, 0, 3600), (0, 16400 + 256 * m, 16400 + 256 * (m + vs.length))] &&
    storesOk S.mem 0 (16400 + 256 * m) (.var 50) vs &&
    (List.range vs.length).all fun i => K.contains (vs.getD i (.lit 0), colV (m + i))

/-- The edge of a store's leaf to the next cut. -/
def stEdge (A B : Cut2) (S : SState) : Bool :=
  edgeOkF 18 (kσ A B S) A B 25 S dirtyAll && svKeep (kσ A B S) rKeep && alOk [] (kσ A B S) A B && bdOk [] (kσ A B S) A B

/-- **A cut's stores** pass: one leaf, at `B`, the frame words of the columns left in place. -/
def StChk (A B : Cut2) (T : List (Nat × Val)) (L : List (Nat × Nat × Val)) (m : Nat) (vs : List Sym) : Prop :=
  ∃ l, run code jt cuts A.i A.S = some [l] ∧ (rowCut A && rowCut B && Nat.ble B.rs.length 25 && l.stop == .at B.i &&
    stEdge A B l.S && stOk (kn0 T L) m vs l.S && szOk L && wdOk A L &&
    (colL (m + vs.length)).all fun p => Nat.beq p.2.1 8 && ((offWs l.S.mem 0 p.1 8 && L.contains p) ||
      srcOk A (kn0 T L) l.S p.1 p.2.2)) = true

/-- The test of the row being the block's last. -/
def lastC : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 1006))

/-- The ghosts the last store's edges keep. -/
def lastKeep : List Nat := 17 :: 24 :: keepG ++ [1006, 1007, 1040, 1043, 1117, 107]

/-- The words of the four columns from `m`, as the stores' cuts give them. -/
def stVs (m : Nat) : List Sym := (List.range 4).map fun i =>
  if Nat.ble (m + i) 31 then .var (1224 + (m + i)) else .load 0 (1800 + 8 * (m + i)) 8

/-- **The last cut's stores** pass: to the next row's head, or to the end. -/
def LastChk (A : Cut2) : Prop :=
  ∃ lv, run code jt cuts A.i A.S = some lv ∧ (rowCut A && A.aliases.lookup keyRows == some (21, 0) && wdOk A (colL 133))
      = true ∧
    lv.all (fun l => stOk (kn0 [] (colL 133)) 133 (stVs 133) l.S &&
    match l.stop with
    | .at n =>
      (Nat.beq n cW.i && l.conds.contains (lastC, true) && Nat.ble 21 (pOf edgeCap A cW) &&
        edgeOkF 18 (kσ A cW l.S) A cW (pOf edgeCap A cW) l.S dirtyAll && svKeep (kσ A cW l.S) lastKeep &&
        svIs (kσ A cW l.S) (enG (.load 21 8 8) (.bin .add .W64 (.var 50) (.lit 1)))) ||
      (Nat.beq n cE.i && l.conds.contains (lastC, false) && Nat.ble cE.rs.length (pOf edgeCap A cE) &&
        edgeOkF 18 (kσ A cE l.S) A cE (pOf edgeCap A cE) l.S dirtyAll && svKeep (kσ A cE l.S) (17 :: keepG) &&
        svIs (kσ A cE l.S) [(103, .var 1040), (105, .var 107), (112, .var 1007), (113, .lit 32), (114, .var 1043)])
    | _ => false) = true

section
variable [Kraken.Labels] (J : Job)

/-- **The buffer with the first `m` columns of row `j` written**, the rows before it whole. -/
def BufP (j m : Nat) (d : DataMem) : Prop :=
  ∀ c < 137, ∀ κ < 32, ∀ u < 8, d.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + (256 * c + 8 * κ + u))) =
    some (Sym.byteOf (if κ = j ∧ c < m then J.val j (colV c) else kWord (cellOf (J.bufAt shape j) c κ)) u)

/-- **What a cut of row `j`'s stores holds**: as `RowIn`, the buffer with the row's first `m` columns. -/
structure RowS (j m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  com : Common J g d
  hst : J.st < J.nR
  post : PostW J g
  lanes : J.Lanes J.n d
  outs : J.Outs J.n d
  buf : BufP J j m d.dmem
  hj : j < J.n
  row : g 50 = BitVec.ofNat 64 j
  ali : ∀ p ∈ aliL, ∀ u < p.2.2, Fr J (g (baseG p.1) + BitVec.ofNat 64 p.2.1 + BitVec.ofNat 64 u)
  lt : ∀ i, J.ix j i < 2 ^ 32
  len10 : (J.kop j).1.length = 10
  len30 : (J.kr j).r.size = 30

/-- At a cut of the stores: the facts, and the frame words of the columns left. -/
def StAt' (m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ j, RowS J j m g d ∧ FrW J j (colL m) d

end

end

public section

/-- Entry `i` of a mapped list as an array. -/
theorem mapA {α : Type} (l : List α) (f : α → K) (d : α) {i : Nat} (h : i < l.length) :
    ((l.map f).toArray)[i]?.getD 0 = f (l.getD i d) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem appL {α : Type} {a b : Array α} {i n : Nat} (hn : a.size = n) (h : i < n) : (a ++ b)[i]? = a[i]? :=
  Array.getElem?_append_left (by omega)

theorem appR {α : Type} {a b : Array α} {i n : Nat} (hn : a.size = n) (h : n ≤ i) : (a ++ b)[i]? = b[i - n]? := by
  rw [Array.getElem?_append_right (by omega), hn]

/-- **A row's columns** are `colV`'s values. -/
theorem keccakRow_col [Kraken.Labels] (J : Job) {j c : Nat} (hc : c < 137) (h10 : (J.kop j).1.length = 10)
    (h30 : (J.kr j).r.size = 30) :
    kWord ((keccakRow (J.a.ctx .keccak) (J.kr j) (J.inp j) (LeanVM.Semantics.keccakF1600 (J.inp j))).getD c 0) =
      J.val j (colV c) := by
  set ctx := J.a.ctx .keccak
  set r := J.kr j
  set F := (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2).lane with hF
  set O := LeanVM.Protocol.Verifier.outputWords (LeanVM.Semantics.keccakF1600 (J.inp j)) with hO
  set I := LeanVM.Protocol.Verifier.inputWords (J.inp j) F (r.placed.getD 1 0) (r.placed.getD 2 0) with hI
  have hOl : O.length = 36 := by
    rw [hO]; unfold LeanVM.Protocol.Verifier.outputWords
    rw [List.length_map, List.length_range]; decide +kernel
  have hIl : I.length = 27 := by
    rw [hI]; unfold LeanVM.Protocol.Verifier.inputWords
    rw [List.length_map, List.length_range]; decide +kernel
  have hrow : keccakRow ctx r (J.inp j) (LeanVM.Semantics.keccakF1600 (J.inp j)) =
      #[ctx.gAt r.pc, ctx.gAt r.fp, K.ofLane F, K.ofLane (r.placed.getD 1 0), K.ofLane (r.placed.getD 2 0)] ++
      ((J.kop j).1.map ctx.gAt).toArray ++ #[K.ofLane r.fill, K.ofLane (r.placed.getD 0 0),
          K.ofLane (r.placed.getD 3 0)] ++
      Array.replicate 25 0 ++ (O.map K.ofLane).toArray ++ (I.map K.ofLane).toArray ++ (r.r.toList.map ctx.gAt).toArray
          ++
      #[ctx.gAt r.bytecodeRead] := by
    rw [← List.map_toArray (f := K.ofLane) (l := O), ← List.map_toArray (f := K.ofLane) (l := I),
      ← List.map_toArray (f := ctx.gAt) (l := r.r.toList), Array.toArray_toList]
    rfl
  rw [Array.getD_eq_getD_getElem?, hrow]
  have s1 : (#[ctx.gAt r.pc, ctx.gAt r.fp, K.ofLane F, K.ofLane (r.placed.getD 1 0),
      K.ofLane (r.placed.getD 2 0)] : Array K).size = 5 := rfl
  generalize hA1 : (#[ctx.gAt r.pc, ctx.gAt r.fp, K.ofLane F, K.ofLane (r.placed.getD 1 0),
      K.ofLane (r.placed.getD 2 0)] : Array K) = A1 at s1 ⊢
  have s2 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray).size = 15 := by
    rw [Array.size_append, s1, List.size_toArray, List.length_map, h10]
  generalize hA3 : (#[K.ofLane r.fill, K.ofLane (r.placed.getD 0 0), K.ofLane (r.placed.getD 3 0)] : Array K) = A3
  have s3 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray ++ A3).size = 18 := by rw [Array.size_append, s2, ← hA3]; rfl
  have s4 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray ++ A3 ++ Array.replicate 25 0).size = 43 := by
    rw [Array.size_append, s3, Array.size_replicate]
  have s5 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray ++ A3 ++ Array.replicate 25 0 ++ (O.map K.ofLane).toArray).size =
      79 := by rw [Array.size_append, s4, List.size_toArray, List.length_map, hOl]
  have s6 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray ++ A3 ++ Array.replicate 25 0 ++ (O.map K.ofLane).toArray ++
      (I.map K.ofLane).toArray).size = 106 := by rw [Array.size_append, s5, List.size_toArray, List.length_map, hIl]
  have s7 : (A1 ++ ((J.kop j).1.map ctx.gAt).toArray ++ A3 ++ Array.replicate 25 0 ++ (O.map K.ofLane).toArray ++
      (I.map K.ofLane).toArray ++ (r.r.toList.map ctx.gAt).toArray).size = 136 := by
    rw [Array.size_append, s6, List.size_toArray, List.length_map, Array.length_toList, h30]
  by_cases c1 : c < 5
  · rw [appL s7 (by omega), appL s6 (by omega), appL s5 (by omega), appL s4 (by omega), appL s3 (by omega),
      appL s2 (by omega), appL s1 c1, ← hA1]
    interval_cases c <;> rfl
  by_cases c2 : c < 15
  · rw [appL s7 (by omega), appL s6 (by omega), appL s5 (by omega), appL s4 (by omega), appL s3 (by omega),
      appL s2 c2, appR s1 (by omega), mapA _ _ 0 (by omega)]
    interval_cases c <;> rfl
  by_cases c3 : c < 18
  · rw [appL s7 (by omega), appL s6 (by omega), appL s5 (by omega), appL s4 (by omega), appL s3 c3,
      appR s2 (by omega), ← hA3]
    interval_cases c <;> rfl
  by_cases c4 : c < 43
  · rw [appL s7 (by omega), appL s6 (by omega), appL s5 (by omega), appL s4 c4, appR s3 (by omega),
      Array.getElem?_replicate]
    interval_cases c <;> rfl
  by_cases c5 : c < 79
  · rw [appL s7 (by omega), appL s6 (by omega), appL s5 c5, appR s4 (by omega), mapA _ _ 0 (by omega)]
    have : colV c = .out (c - 43) := by unfold colV; split_ifs <;> first | omega | rfl
    rw [this]
    rfl
  by_cases c6 : c < 106
  · rw [appL s7 (by omega), appL s6 c6, appR s5 (by omega), mapA _ _ 0 (by omega)]
    have : colV c = .inp (c - 79) := by unfold colV; split_ifs <;> first | omega | rfl
    rw [this]
    rfl
  by_cases c7 : c < 136
  · rw [appL s7 c7, appR s6 (by omega), mapA _ _ 0 (by rw [Array.length_toList]; omega)]
    have : colV c = .gw (c - 93) := by unfold colV; split_ifs <;> first | omega | rfl
    rw [this]
    show kWord (ctx.gAt _) = kWord (ctx.gAt (J.ix j (c - 93)))
    unfold Job.ix
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show c - 93 - 13 = c - 106 by omega, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
      Array.getElem?_toList]
  · obtain rfl : c = 136 := by omega
    rw [appR s7 (by omega)]
    rfl

theorem foldl_mem {α β : Type} {f g : β → α → β} : ∀ {l : List α} (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) →
    l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a List.mem_cons_self]
    exact foldl_mem _ fun b a ha => h b a (List.mem_cons_of_mem _ ha)

/-- `keccakBlock`, a row at a time. -/
theorem keccakBlock_rows (ctx : FillCtx) (start len : Nat)
    (buf : ProverAsm.Model.Witness.Tables.Buf ProverAsm.Model.Witness.Tables.keccakN) :
    keccakBlock ctx start len buf = (List.range len).foldl (fun buf j => setRow buf j
      (keccakRow ctx (ctx.trace.keccak.getD (start + j) default) (ctx.keccakInput (start + j))
        (LeanVM.Semantics.keccakF1600 (ctx.keccakInput (start + j))))) buf := by
  unfold keccakBlock
  refine foldl_mem _ fun buf i hi => ?_
  have hi := List.mem_range.mp hi
  have h1 : ((Array.range len).map fun j => ctx.keccakInput (start + j))[i]? = some (ctx.keccakInput (start + i)) := by
    rw [Array.getElem?_map, Array.getElem?_range]
    simp only [hi, ↓reduceIte, Option.map_some]
  have ha : ((Array.range len).map fun j => ctx.keccakInput (start + j)).getD i default = ctx.keccakInput (start + i) :=
      by
    rw [Array.getD_eq_getD_getElem?, h1, Option.getD_some]
  have hb : (((Array.range len).map fun j => ctx.keccakInput (start + j)).map LeanVM.Semantics.keccakF1600).getD i
      default =
      LeanVM.Semantics.keccakF1600 (ctx.keccakInput (start + i)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h1, Option.map_some, Option.getD_some]
  exact congrArg₂ (fun a b => setRow buf i (keccakRow ctx (ctx.trace.keccak.getD (start + i) default) a b)) ha hb

theorem rowsFold_succ {N : Nat} (f : Nat → Array K) (b : ProverAsm.Model.Witness.Tables.Buf N) (j : Nat) :
    (List.range (j + 1)).foldl (fun buf j => setRow buf j (f j)) b =
      setRow ((List.range j).foldl (fun buf j => setRow buf j (f j)) b) j (f j) := by
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The block's buffer after row `j`. -/
theorem kBuf_succ [Kraken.Labels] (J : Job) {j : Nat} (hj : j < J.n) :
    J.bufAt shape (j + 1) = setRow (J.bufAt shape j) j
      (keccakRow (J.a.ctx .keccak) (J.kr j) (J.inp j) (LeanVM.Semantics.keccakF1600 (J.inp j))) := by
  have hin : (J.a.ctx .keccak).keccakInput (J.st + j) = J.inp j := by
    unfold Job.inp
    simp only [hj, ↓reduceIte]
    unfold FillCtx.keccakInput Job.lane
    congr 1
    funext l
    rw [Nat.add_assoc]
    rfl
  have key := fun len => keccakBlock_rows (J.a.ctx .keccak) J.st len (padBuf .keccak)
  exact (key (j + 1)).trans ((rowsFold_succ _ _ j).trans (congrArg₂ (fun b r => setRow b j r) (key j).symm
    (congrArg (fun i => keccakRow (J.a.ctx .keccak) (J.kr j) i (LeanVM.Semantics.keccakF1600 i)) hin)))

section
variable [Host] {k : Nat} {J : Job}

/-- **The whole row written** is the buffer after it. -/
theorem bufP_all {j : Nat} {d : DataMem} (h : BufP J j 137 d) (hj : j < J.n) (h10 : (J.kop j).1.length = 10)
    (h30 : (J.kr j).r.size = 30) : BufB d (rspOf J.m0 + BitVec.ofNat 64 bufOff) (J.bufAt shape (j + 1)) := by
  intro c hc κ hκ u hu
  have hc : c < 137 := hc
  have hκ : κ < 32 := hκ
  rw [add_off, h c hc κ hκ u hu, kBuf_succ J hj]
  refine congrArg (fun x => some (Sym.byteOf x u)) (Eq.trans ?_ (congrArg kWord
    (cellOf_setRow (N := 137) (J.bufAt shape j) _ hc hκ)).symm)
  by_cases hk : κ = j
  · subst hk
    simp only [hc, and_self, ↓reduceIte]
    exact (keccakRow_col J hc h10 h30).symm
  · simp only [hk, false_and, ↓reduceIte]
    rfl

omit [Host] in
theorem bufP_zero [Kraken.Labels] {j : Nat} {d : DataMem} (h : BufB d (rspOf J.m0 + BitVec.ofNat 64 bufOff)
    (J.bufAt shape j)) :
    BufP J j 0 d := fun c hc κ hκ u hu => by
  have := h c hc κ hκ u hu
  rw [add_off] at this
  simpa using this

/-- **A leaf that stores columns `m` to `m + vs.length - 1`.** -/
theorem st_row (hJ : Start J) {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j m : Nat}
    (hR : RowS J j m g st.data) {K : List (Sym × Val)} (hK : ∀ p ∈ K, p.1.eval (A.envAt k g st.data) = J.val j p.2)
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {vs : List Sym} (h : stOk K m vs S = true) :
    RowS J j (m + vs.length) g d := by
  simp only [stOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hle, hf⟩, hw⟩, hs⟩, hv⟩ := h
  have hr := frame_region hcA.k hA st.data
  have hsz : shape.fs = frameSize + 8 := rfl
  have hfs : frameSize = 51488 := rfl
  have hbo : bufOff = 16392 := rfl
  have hrr : runRows = 32 := rfl
  have hsame : ∀ o, o < frameSize → (3592 ≤ o ∧ o < 16392 + 256 * m) ∨ (3592 ≤ o ∧ 16392 + 256 * (m + vs.length) ≤ o) →
      d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
    fun o ho hout => frame_same_l hJ hA hcA.k.r0 hm hw (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl) ho fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only <;> omega
  have hj32 : j < 32 := by
    have := hR.hj
    unfold Job.n at this
    omega
  refine ⟨common_leaf hJ hcA.k hA hR.com hm (b := false) (Shape.frameOk_of_F hf) (fun _ _ => rfl), hR.hst, hR.post,
    lanes_keep hR.lanes (fun i hi => hsame _ (by omega) (.inl (by omega))), fun jj hjj i hi => ?_,
    fun c hc κ hκ u hu => ?_, hR.hj, hR.row, hR.ali, hR.lt, hR.len10, hR.len30⟩
  · have h := hR.outs jj hjj i hi
    have : jj < 32 := hjj
    rw [lanesBytes_length] at hi
    rw [add_off] at h ⊢
    rw [hsame _ (by omega) (.inl (by omega))]
    exact h
  · have hold := hR.buf c hc κ hκ u hu
    by_cases hcm : m ≤ c ∧ c < m + vs.length
    · have hsb := store_byte hm hr hs (c := c - m) (k := κ) (u := u) (by omega) hκ hu (by rw [hsz]; omega)
      rw [show 16400 + 256 * m + 256 * (c - m) + 8 * κ + u = bufOff + (256 * c + 8 * κ + u) + 8 by
          omega, frag_off] at hsb
      rw [hsb]
      have h50 : (Sym.var 50).eval (A.envAt k g st.data) = BitVec.ofNat 64 j := hR.row
      rw [h50]
      by_cases hκj : κ = j
      · subst hκj
        simp only [↓reduceIte, true_and, hcm.2]
        have := List.all_eq_true.mp hv (c - m) (List.mem_range.mpr (by omega))
        rw [hK _ (List.contains_iff_mem.mp this), show m + (c - m) = c by omega]
      · have hne : ¬ BitVec.ofNat 64 j = BitVec.ofNat 64 κ := fun h => hκj (by
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega)
        simp only [hne, hκj, ↓reduceIte, false_and]
        congr 2
        refine load8_of_bytes fun u' hu' => ?_
        have h := hR.buf c hc κ hκ u' hu'
        simp only [hκj, false_and, ↓reduceIte] at h
        rw [Env.base_eq hr, show 16400 + 256 * m + 256 * (c - m) + 8 * κ + u' = bufOff + (256 * c + 8 * κ + u') + 8 by
            omega,
          frag_off]
        exact h
    · rw [hsame _ (by omega) (by omega), hold]
      have : c < m ↔ c < m + vs.length := by omega
      simp only [this]

/-- The known expressions' values. -/
theorem kn0_eval {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j m : Nat}
    (hR : RowS J j m g st.data) {T : List (Nat × Val)} (hT : Vals J j T g) {L : List (Nat × Nat × Val)}
    (hL : FrW J j L st.data) (hs : szOk L = true) (hwd : wdOk A L = true) :
    ∀ p ∈ kn0 T L, p.1.eval (A.envAt k g st.data) = J.val j p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact hT q hq
    · exact frW_load hcA hA hR.lt hL hs p h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq, h48⟩ := List.mem_filter.mp hq
    have hw := List.all_eq_true.mp hwd q hq
    simp only [h48, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, List.any_eq_true, beq_iff_eq] at hw
    obtain ⟨h8, w, hw, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
    have hb := Env.base_eq (frame_region hcA.k hA st.data)
    have e1 : (A.envAt k g st.data).load 0 q.1 8 = w.v.eval (A.envAt k g st.data) := load8_of_bytes fun u hu => by
      have := hA.m.known w hw u (by omega)
      rwa [h1, h2] at this
    have e2 : (A.envAt k g st.data).load 0 q.1 8 = J.val j q.2.2 := load8_of_bytes fun u hu => by
      rw [hb]
      exact hL q hq u (by omega)
    rw [h4] at e1
    exact e1.symm.trans e2

omit [Host] in
/-- The facts at ghosts that keep the row's. -/
theorem RowS.ghosts [Kraken.Labels] {j m : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : RowS J j m g d)
    (hg : ∀ x ∈ rKeep, g' x = g x) : RowS J j m g' d :=
  { h with
    com := ⟨h.com.1, h.com.2.1, fun x hx =>
      (hg x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))).trans (h.com.2.2 x hx)⟩
    post := h.post.keep fun x hx => hg x (List.mem_append_right _ (by revert x; decide))
    row := (hg 50 (by decide)).trans h.row
    ali := fun p hp => by rw [hg _ (aliL_base p hp).1]; exact h.ali p hp }

/-- **A cut's stores.** -/
theorem st_step (hp : Placed code k) (hJ : Start J) {A B : Cut2} {T : List (Nat × Val)} {L : List (Nat × Nat × Val)}
    {m : Nat} {vs : List Sym} (h : StChk A B T L m vs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A (fun g d => ∃ j, RowS J j m g d ∧ Vals J j T g ∧ FrW J j L d) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧
      At2 k J.m0 8 J.Out H0 B (StAt' J (m + vs.length)) g' st') st := by
  obtain ⟨l, hw, hchk⟩ := h
  obtain ⟨j, hR, hT, hL⟩ := hA.p
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hlen⟩, hstop⟩, hed⟩, hst⟩, hsz⟩, hwd⟩, hfr⟩ := hchk
  have hcA : RCut A := hcA
  have hcB : RCut B := hcB
  have hK := kn0_eval hcA hA hR hT hL hsz hwd
  simp only [stEdge, Bool.and_eq_true] at hed
  obtain ⟨⟨⟨hok, hkp⟩, hal⟩, hbd⟩ := hed
  refine walkK hp hJ hcA.k hA hw ⟨by show l.stop.RetOk _ k; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hg : ∀ x ∈ rKeep, gOf (kσ A B l.S) (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hkp hx
  have h17 := hg 17 (by decide)
  have hR' := (st_row hJ hcA hA hR hK hm hst).ghosts hg
  have hab := al_bd (B := B) hJ hcA hcB hA hR'.com hg (ex := []) (fun _ _ => rfl) hR.ali hal hbd
  refine .done _ ⟨_, hg 50 (by decide), hA.next hm hpc (edgeOk2_of_edgeOkF hok)
    (fresh_bytesN hJ.pre hJ.s8 hcB.k (by decide) (h17.trans (Fragment.base17 hA)) fun r hr b n hb => ?_) hab.1 hab.2
    (fun a h => dirty_cov (H := H0) hcA.k hcB.k h17 (fun _ hq => hq) a h fun _ h => h) ⟨j, hR', fun p hp u hu => ?_⟩⟩
  · have := regions_lt (B := B.toCut) hb
    exact absurd (show r < B.rs.length from this) (by omega)
  · have h := List.all_eq_true.mp hfr p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at h
    obtain ⟨h8, h⟩ := h
    rcases h with ⟨ho, hin⟩ | h
    · have hr := frame_region hcA.k hA st.data
      have hle : p.1 + 8 ≤ shape.fs := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        have := List.mem_range.mp hi
        show 1800 + 8 * (m + vs.length + i) + 8 ≤ 51496
        omega
      have hs := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hr hle (untouched_of_offWs ho) u (by omega)
      rw [add_off] at hs
      exact hs.trans (hL p hin u hu)
    · exact src_word hcA hA hK hm h u (by omega)

omit [Host] in
theorem lastC_eval [Kraken.Labels] {E : Env} {j n : Nat} (h50 : E.vars 50 = BitVec.ofNat 64 j)
    (hn : E.vars 1006 = BitVec.ofNat 64 n) (hj : j < 32) (hn32 : n ≤ 32) : lastC.eval E = !decide (j + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 50) (BitVec.ofNat 64 1)) (E.vars 1006)) = _
  rw [h50, hn, add64, ← BitVec.ofNat_add, eq64]
  by_cases h : j + 1 = n
  · subst h
    simp
  · have h' : ¬ BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 n := fun he => h (by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega)
    simp [h, h']

omit [Host] in
/-- The block's rows written are the block's buffer. -/
theorem blockOut_n [Kraken.Labels] (h : J.st < J.nR) : blockOut .keccak J.a J.t = J.bufAt shape J.n := by
  rw [show blockOut .keccak J.a J.t = J.bufAt shape (J.cnt shape) from Blk.blockOut_eq shape J h]
  congr 1
  exact Nat.min_comm _ _

/-- **The last stores**: to the next row's head, or to the end. -/
theorem last_step (hp : Placed code k) (hJ : Start J) {A : Cut2} (h : LastChk A) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A (StAt' J 133) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', (∃ j, j + 1 < J.n ∧ g 50 = BitVec.ofNat 64 j ∧
      At2 k J.m0 8 J.Out H0 cW (RowH J (j + 1)) g' st') ∨ At2 k J.m0 8 J.Out H0 cE (EAt J) g' st') st := by
  obtain ⟨lv, hw, hcA, hall⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hcA
  obtain ⟨⟨hcA, hka⟩, hwd⟩ := hcA
  have hcA : RCut A := hcA
  obtain ⟨j, hR, hL⟩ := hA.p
  have hK := kn0_eval hcA hA hR (T := []) (fun p hp => absurd hp List.not_mem_nil) hL (by decide +kernel) hwd
  have hn32 := (Job.n_bounds hJ hR.hst).2.1
  have hrr : runRows = 32 := rfl
  have hj := hR.hj
  have hC := lastC_eval (E := A.envAt k g st.data) (j := j) (n := J.n) hR.row hR.post.1 (by omega) (by omega)
  refine walkK hp hJ hcA.k hA hw (allOf_of_forall fun l hl => ?_) (allOf_of_forall fun l hl st' ⟨hm, hc, hs⟩ => ?_)
  · have h := List.all_eq_true.mp hall l hl
    split at h
    · rename_i n hn; rw [hn]; trivial
    · simp only [Bool.and_false, Bool.false_eq_true] at h
  have h := List.all_eq_true.mp hall l hl
  simp only [Bool.and_eq_true] at h
  obtain ⟨hst, h⟩ := h
  have hR' : RowS J j 137 g st'.data := st_row hJ hcA hA hR hK hm hst
  have hbuf := bufP_all hR'.buf hj hR.len10 hR.len30
  split at h
  swap
  · cases h
  rename_i n hn
  rw [hn] at hs
  have hpc : st'.pc = Host.addrOf (k + n) := hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.contains_iff_mem] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, hcd⟩, hp21⟩, hok⟩, hkp⟩, hsv⟩ | ⟨⟨⟨⟨⟨rfl, hcd⟩, hple⟩, hok⟩, hkp⟩, hsv⟩
  · -- the next row's head
    have hlast := hC.symm.trans (mem_of_allOf hc hcd)
    have hne : j + 1 ≠ J.n := by simpa using hlast
    have hg : ∀ x ∈ lastKeep, gOf (kσ A cW l.S) (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hkp hx
    have b21 : (A.envAt k g st.data).base 21 = g 24 := base_row hcA (by decide) g st.data
    have h24 : g 24 = startG J.y J.m0 42 + BitVec.ofNat 64 160 := by
      have h := hA.m.aliases keyRows 21 0 hka
      rw [b21, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      rw [← h, ← hR.com.2.2 42 (by decide)]
      show BinOp.apply .add .W64 (g 42) (BitVec.ofNat 64 160) = _
      rw [add64]
    have h50 : gOf (kσ A cW l.S) (A.envAt k g st.data) 50 = BitVec.ofNat 64 (j + 1) := by
      rw [gOf_svIs (env := A.envAt k g st.data) hsv (x := 50) (e := .bin .add .W64 (.var 50) (.lit 1)) (by simp [enG])]
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [hR.row, add64, ← BitVec.ofNat_add]
    refine .done _ ⟨_, .inl ⟨j, by omega, hR.row, row_enter hJ hcA.k hA hm hpc hp21 (edgeOk2_of_edgeOkF hok)
      ⟨⟨hR'.com.1, hR'.com.2.1, fun x hx => (hg x (by unfold lastKeep; simp [hx])).trans (hR'.com.2.2 x hx)⟩, hR.hst,
        hR'.post.keep fun x hx => hg x (List.mem_append_right _ hx), hR'.lanes, hR'.outs, hbuf, by omega, h50⟩
      (hg 17 (by decide)) (hR.com.2.2 1083 (by decide)) ((hg 24 (by decide)).trans h24) hsv fun cp hcp hf => ?_⟩⟩
    refine (ProverAsm.Commit.X64.LeafHash.load_of_wordAt (v := cp.toNat) (by decide) ?_).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [b21, h24]
    exact wordAt_agree (ProverAsm.Bus.X64.wordAt_of_usizeAt hcp) fun u hu => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact reads_same hJ.pre hJ.s8 hcA.k hA (hf u hu)
  · -- the end
    have hlast := hC.symm.trans (mem_of_allOf hc hcd)
    have hne : j + 1 = J.n := by simpa using hlast
    have hg : ∀ x ∈ 17 :: keepG, gOf (kσ A cE l.S) (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hkp hx
    have h17 := hg 17 (by decide)
    have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hJ.pre.2.2.2.2.1.1; have := hJ.s8; omega
    obtain ⟨h32, hrbx, -, hr12, hr13, hr14, -⟩ := hJ.pre.1
    obtain ⟨-, p2, p3, p4, -, p6⟩ := hR.post
    have ev : ∀ x e, (x, e) ∈ [(103, Sym.var 1040), (105, .var 107), (112, .var 1007), (113, .lit 32), (114, .var 1043)]
        →
        gOf (kσ A cE l.S) (A.envAt k g st.data) x = e.eval (A.envAt k g st.data) := fun x e h => gOf_svIs hsv h
    refine .done _ ⟨_, .inr (hA.next (B := cE) (lim := dirtyAll) hm hpc (edgeOk2_of_edgeOkF hok)
      (fresh2_none hple) (fun q hq => (List.not_mem_nil hq).elim)
      (align_ok h32 h8 hJ.pre.2.2.2.2.2.2.2.2.1 ((base_of (v := 17) (n := frameSize + 8) rfl _ _).trans
        (h17.trans (Fragment.base17 hA))))
      (fun a h => dirty_cov (H := H0) hcA.k cE_cut h17 (fun _ hq => hq) a h fun _ h => h)
      ⟨⟨hR'.com.1, hR'.com.2.1, fun x hx => (hg x (List.mem_cons_of_mem _ hx)).trans (hR'.com.2.2 x hx)⟩,
        fun x hx => ?_, ?_⟩)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (ev 103 (.var 1040) (by decide)).trans (p3.trans (eq_ofNat_of_toNat hrbx).symm)
      · exact (ev 105 (.var 107) (by decide)).trans p6
      · exact (ev 112 (.var 1007) (by decide)).trans (p2.trans (eq_ofNat_of_toNat hr12).symm)
      · exact (ev 113 (.lit 32) (by decide)).trans (eq_ofNat_of_toNat hr13).symm
      · refine (ev 114 (.var 1043) (by decide)).trans (p4.trans (eq_ofNat_of_toNat (hr14.trans ?_)).symm)
        rw [Nat.mul_comm]
    · rw [blockOut_n hR.hst, ← hne]
      exact hbuf

end

end

end ProverAsm.Layout.FillJob.Keccak
