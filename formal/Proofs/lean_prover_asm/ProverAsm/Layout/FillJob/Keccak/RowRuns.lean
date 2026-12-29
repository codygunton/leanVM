module

public import ProverAsm.Layout.FillJob.Keccak.RowClmul
public import ProverAsm.Layout.FillJob.Keccak.RowConst
public import ProverAsm.Layout.FillJob.Keccak.RowFrame

/-!
# `KECCAK`'s rows: the 30 counts' lookups

Count `q`'s index is a frame word the code copied from the trace row, and its word goes to a frame word (`qL q`, the
frame words at its cuts). Its `gpow[x]` and `TABLES.0[x]` loads are one cut, `rGq q`; from both tables' loads (`rTq q`)
the walk reverses the operands (`rRq q`) and multiplies inline. `QChk`, `RqChk` and `TqChk` are the checks of the three
walks; `q_step` and `tq_step` their steps.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Layout.FillJob ProverAsm.Layout.FillJob.Block
open ProverAsm.Bus.X64.LayoutTables.Clmul (revL eval_revL)
open ProverAsm.Contract.Layout.FillJobKeccak (code)

@[expose] public section

/-- The input words' ghosts and the output words'. -/
def inT : List (Nat × Val) := (List.range 27).map fun v => (1192 + v, .inp v)
def outT : List (Nat × Val) := (List.range 36).map fun w => (1393 + w, .out w)

/-- The input and output words at the counts' cuts: every edge keeps them (`QX`). -/
def ioT : List (Nat × Val) := inT ++ outT
def ioG : List Nat := ioT.map (·.1)

/-- **The ghosts' values at the counts' cuts**: the flag word, the words of lookups 0 to 11, the placed write's words,
the read limb. -/
def runT : List (Nat × Val) :=
  [(1044, .flag), (1056, .gw 0), (1088, .gw 1), (1084, .gw 2), (1052, .gw 3), (1028, .gw 4), (1016, .gw 5),
    (1012, .gw 6), (1024, .gw 7), (1072, .gw 8), (1020, .gw 9), (1068, .gw 10), (1104, .gw 11), (1048, .placed 0),
    (1008, .placed 1), (1032, .placed 2), (1096, .placed 3), (1092, .fill)]

/-- **The frame words at count `q`'s cuts**: the words of the counts before it, the indices of those after it. -/
def qL (q : Nat) : List (Nat × Nat × Val) :=
  ((List.range q).map fun p => (1768 + 8 * p, 8, .gw (13 + p))) ++
    ((List.range 30).filter fun p => decide (q < p)).map fun p => (3464 + 4 * p, 4, .ix (13 + p))

/-- Count `q`'s cuts. -/
def qG (q : Nat) : Cut2 :=
  [rGq0, rGq1, rGq2, rGq3, rGq4, rGq5, rGq6, rGq7, rGq8, rGq9, rGq10, rGq11, rGq12, rGq13, rGq14, rGq15, rGq16, rGq17,
    rGq18, rGq19, rGq20, rGq21, rGq22, rGq23, rGq24, rGq25, rGq26, rGq27, rGq28, rGq29].getD q cE
def qT (q : Nat) : Cut2 :=
  [rTq0, rTq1, rTq2, rTq3, rTq4, rTq5, rTq6, rTq7, rTq8, rTq9, rTq10, rTq11, rTq12, rTq13, rTq14, rTq15, rTq16, rTq17,
    rTq18, rTq19, rTq20, rTq21, rTq22, rTq23, rTq24, rTq25, rTq26, rTq27, rTq28, rTq29].getD q cE
def qR (q : Nat) : Cut2 :=
  [rRq0, rRq1, rRq2, rRq3, rRq4, rRq5, rRq6, rRq7, rRq8, rRq9, rRq10, rRq11, rRq12, rRq13, rRq14, rRq15, rRq16, rRq17,
    rRq18, rRq19, rRq20, rRq21, rRq22, rRq23, rRq24, rRq25, rRq26, rRq27, rRq28, rRq29].getD q cE

/-- The table of `bytecode_read`'s cuts: the counts' words moved to ghosts. -/
def lastT : List (Nat × Val) := runT ++ (List.range 30).map fun p => (1160 + p, .gw (13 + p))

/-- `lastT` past the load of `gpow`, two of its words in registers too. -/
def lastT2 : List (Nat × Val) := lastT ++ [(113, .gw 2), (115, .gw 1)]

/-- The lookup after count `q - 1`: count `q`, or `bytecode_read`'s. -/
def qN (q : Nat) : Nx :=
  if q < 30 then ⟨13 + q, qG q, qT q, qG q, runT, runT, runT⟩ else ⟨12, rG12, rT12, rZ12, lastT, lastT2, lastT2⟩

/-- Its index at the cuts before it. -/
def qE (q : Nat) : Sym := if q < 30 then .load 0 (3464 + 4 * q) 4 else .load 23 168 4

/-- The frame words its cuts keep. -/
def qL' (q : Nat) : List (Nat × Nat × Val) := if q < 30 then qL q else []

/-- A leaf at a cut of the lookup `N` passes `f`. -/
def atNx (N : Nx) (f : Cut2 → SState → Bool) (lv : List Leaf) : Bool :=
  lv.all fun l => match l.stop with
    | .at n => [N.G, N.T, N.Z].all fun B => !(Nat.beq n B.i) || f B l.S
    | _ => true

/-- A lookup's walk keeps the frame words and the input and output words. -/
def frLeaves (A : Cut2) (K : List (Sym × Val)) (L L' : List (Nat × Nat × Val)) (N : Nx) (lv : List Leaf) : Bool :=
  atNx N (fun B S => svKeep (kσ A B S) ioG && frOk K L L' S) lv

/-- **The walk from count `q`'s word to the next lookup** passes, from cut `A` with the constants `ws` known. -/
def QChk (A : Cut2) (ws : List Write) (q : Nat) (ph : Ph) : Prop :=
  ∃ lv, run code jt cuts A.i (withKn A.S ws) = some lv ∧ cstOk ws = true ∧ szOk (qL q) = true ∧
    lkChk A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qE (q + 1)) (.bin .shr .W32 (qE (q + 1)) (.lit 16))
      (.var 44) (qN (q + 1)) lv = true ∧
    frLeaves A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qL q) (qL' (q + 1)) (qN (q + 1)) lv = true

/-- `QChk` without constants. -/
theorem QChk.nil {A : Cut2} {q : Nat} {ph : Ph} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (h : (szOk (qL q) && lkChk A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qE (q + 1))
      (.bin .shr .W32 (qE (q + 1)) (.lit 16)) (.var 44) (qN (q + 1)) lv &&
      frLeaves A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qL q) (qL' (q + 1)) (qN (q + 1)) lv) = true) :
    QChk A [] q ph := by
  simp only [Bool.and_eq_true] at h
  refine ⟨lv, ?_, rfl, h.1.1, h.1.2, h.2⟩
  rw [show withKn A.S [] = A.S by simp only [withKn, List.append_nil]]
  exact hw

/-- `QChk` with the product's constants. -/
theorem QChk.cl {A : Cut2} {q : Nat} {ph : Ph} {lv : List Leaf} (hw : run code jt cuts A.i (withCl A.S) = some lv)
    (h : (szOk (qL q) && lkChk A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qE (q + 1))
      (.bin .shr .W32 (qE (q + 1)) (.lit 16)) (.var 44) (qN (q + 1)) lv &&
      frLeaves A (known runT (frK (qL q) ++ ph.res (.gw (13 + q)))) (qL q) (qL' (q + 1)) (qN (q + 1)) lv) = true) :
    QChk A clWs q ph := by
  simp only [Bool.and_eq_true] at h
  exact ⟨lv, hw, by decide +kernel, h.1.1, h.1.2, h.2⟩

/-- **The walk that reverses the operands** passes: one leaf, at `rRq q`. -/
def tqChk (A B : Cut2) (L : List (Nat × Nat × Val)) (lv : List Leaf) : Bool :=
  match lv with
  | [l] => rowCut A && rowCut B && A.rs.drop 25 == [(28, 8), (29, 8)] && Nat.ble B.rs.length 27 && l.stop == .at B.i &&
      rowEdgeOk (kσ A B l.S) A B l.S 27 && svKeep (kσ A B l.S) (runT.map (·.1)) && svKeep (kσ A B l.S) ioG && frOk [] L
          L l.S &&
      sv (kσ A B l.S) 102 == .load 25 0 8 && sv (kσ A B l.S) 115 == .load 26 0 8 &&
      sv (kσ A B l.S) 300 == vlaneAt (revL (.load 26 0 8) (.load 25 0 8)) 0 &&
      sv (kσ A B l.S) 301 == vlaneAt (revL (.load 26 0 8) (.load 25 0 8)) 1
  | _ => false

def TqChk (A B : Cut2) (q : Nat) : Prop :=
  ∃ lv, run code jt cuts A.i (withKn A.S clWs) = some lv ∧ cstOk clWs = true ∧ tqChk A B (qL q) lv = true

theorem TqChk.mk {A B : Cut2} {q : Nat} {lv : List Leaf} (hw : run code jt cuts A.i (withCl A.S) = some lv)
    (h : tqChk A B (qL q) lv = true) : TqChk A B q := ⟨lv, hw, by decide +kernel, h⟩

/-- The value the first store at `o` of the frame region stores. -/
def stored (S : SState) (o : Nat) : Sym := ((firstOverlap 0 o 8 S.mem).map (·.v)).getD (.lit 0)

/-- The frame words of count `q` and the input and output words, as a lookup's more facts. -/
def QX [Kraken.Labels] (J : Job) (L : List (Nat × Nat × Val)) (j : Nat) (g : Nat → BitVec 64) (m : MachineData) :
    Prop :=
  FrW J j L m ∧ Vals J j ioT g

end

public section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
theorem atNx_leaf {N : Nx} {f : Cut2 → SState → Bool} {lv : List Leaf} (h : atNx N f lv = true) {l : Leaf} (hl : l ∈ lv)
    {B : Cut2} (hB : B ∈ [N.G, N.T, N.Z]) (hs : l.stop = .at B.i) : f B l.S = true := by
  have h := List.all_eq_true.mp h l hl
  rw [hs] at h
  have h := List.all_eq_true.mp h B hB
  rw [show Nat.beq B.i B.i = true from Nat.beq_refl _] at h
  exact h

/-- **From count `q`'s word to the next lookup**. -/
theorem q_step (hp : Placed code k) (hJ : Start J) {A : Cut2} {ws : List Write}
    {q : Nat} {ph : Ph} (hph : (∃ v, ph = .R v ∧ prodOk v = true) ∨ ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8)))
    (h : QChk A ws q ph) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A (LkAt J (13 + q) runT (QX J (qL q)) ph) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧ AtNx J k (qN (q + 1)) (QX J (qL' (q + 1))) g' st') st := by
  obtain ⟨lv, hw, hcs, hsz, hchk, hfr⟩ := h
  obtain ⟨j0, hR0, -⟩ := hA.p
  have hcA : RCut A := by
    simp only [lkChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1
  refine look_step hJ hA (.inr (.inr hph)) hchk (fun j hR hx => frW_load hcA hA hR.lt hx.1 hsz)
    (fun j hR hT hx hres l hl B hB hs d hm => ?_) fun hret _ cont => walkKn hp hJ hcA hA hR0.com hcs hw hret cont
  have h := atNx_leaf hfr hl hB hs
  simp only [Bool.and_eq_true] at h
  exact ⟨frW_leaf hcA hA hx.1 (known_eval hJ hcA hA hR hT fun p hp =>
      (List.mem_append.mp hp).elim (frW_load hcA hA hR.lt hx.1 hsz p) (hres p)) hm h.2,
    fun p hp => (gOf_svKeep h.1 (List.mem_map_of_mem hp)).trans (hx.2 p hp)⟩

/-- **From both tables' loads to the reversed operands.** -/
theorem tq_step (hp : Placed code k) (hJ : Start J) {A B : Cut2} {q : Nat} (h : TqChk A B q) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A (LkAt J (13 + q) runT (QX J (qL q)) .T) g st) (v : Sym) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧
      At2 k J.m0 8 J.Out H0 B (LkAt J (13 + q) runT (QX J (qL q)) (.R v)) g' st') st := by
  obtain ⟨lv, hw, hcs, hchk⟩ := h
  obtain ⟨j, hR, hT, hx, a, b, hLa, hLb, hab⟩ := hA.p
  match lv, hchk, hw with
  | [l], hchk, hw =>
  simp only [tqChk, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hrA⟩, hlen⟩, hstop⟩, hed⟩, hTk⟩, hio⟩, hfr⟩, h102⟩, h115⟩, h300⟩, h301⟩ := hchk
  have hcA : RCut A := hcA
  have hcB : RCut B := hcB
  have hr25 : ∀ r x, [(28, 8), (29, 8)][r]? = some (x, 8) → A.rs[25 + r]? = some (x, 8) := fun r x h => by
    rw [← hrA, List.getElem?_drop] at h
    exact h
  have ha : (Sym.load 25 0 8).eval (A.envAt k g st.data) = a :=
    load8_of_bytes fun u hu => by rw [base_of (hr25 0 28 rfl), Nat.zero_add]; exact hLa u hu
  have hb : (Sym.load 26 0 8).eval (A.envAt k g st.data) = b :=
    load8_of_bytes fun u hu => by rw [base_of (hr25 1 29 rfl), Nat.zero_add]; exact hLb u hu
  have hrev := eval_revL (env := A.envAt k g st.data) (.load 26 0 8) (.load 25 0 8)
  refine walkKn hp hJ hcA hA hR.com hcs hw ⟨by show l.stop.RetOk _ k; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hE := rowEdge (B := B) hJ hcA hA hR hm hed
  refine .done _ ⟨_, hE.keep 50 (by decide), row_edge hJ hcA hcB hA hR hm hpc (p := 27) (by decide) hed
    (fun r hr b n hb => ?_) ⟨j, hE.row, fun p hp => (gOf_svKeep hTk (List.mem_map_of_mem hp)).trans (hT p hp),
      ⟨frW_leaf hcA hA hx.1 (K := []) (fun p hp => absurd hp List.not_mem_nil) hm hfr,
        fun p hp => (gOf_svKeep hio (List.mem_map_of_mem hp)).trans (hx.2 p hp)⟩, a, b, ?_, ?_, ?_, ?_, hab⟩⟩
  · have := regions_lt (B := B.toCut) hb
    exact absurd (show r < B.rs.length from this) (by omega)
  · exact (gOf_of_sv h102).trans ha
  · exact (gOf_of_sv h115).trans hb
  · exact (gOf_of_sv h300).trans (hrev.1.trans (congrArg _ hb))
  · exact (gOf_of_sv h301).trans (hrev.2.trans (congrArg _ ha))

end

end ProverAsm.Layout.FillJob.Keccak
