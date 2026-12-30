module

public import ProverX64V3Clmul.Ntt.Rebuild.Line
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the state of the loops

The claim's loops are over the batches `t` of residues, the groups `o` of 8 lanes, the cosets and their rows, and the 8
lines of a row.

- `Prog`: the words written when the code is at a batch, 8 lanes, a sub-block and a line of it. `Held`: these words have
  their values. `Held.keep`, `Held.line`: after writes elsewhere, and after a line more.
- `Loop`: what holds in all the loops. `Loop.next`: after a step.
- `loopW` and its parts: the frame's words. `Cooked`: a coset's live rows in the scratch.
- `LineIx`: a line's indices. Its lemmas place the line in the claim's rows.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters ProverAsm.Model.Ntt

set_option Elab.async false

@[expose] public section

/-! ## The words written -/

/-- **The words of the claim's rows written** when the code is at batch `t`, lanes `8 o` to `8 o + 7`,
    sub-block `pos` and
line `s`. -/
def Prog (x : RbArgs) (c : Claim) (t o pos s r l : Nat) : Prop :=
  c.start ≤ r % 2 ^ x.ls / 8 ∧ (r % 2 ^ x.ls / 8 < t ∨ r % 2 ^ x.ls / 8 = t ∧ (l / 8 < o ∨ l / 8 = o ∧
    (r / 2 ^ x.ls < pos ∨ r / 2 ^ x.ls = pos ∧ r % 2 ^ x.ls % 8 < s)))

def Held (x : RbArgs) (c : Claim) (t o pos s : Nat) (d : DataMem) : Prop :=
  ∀ r < x.outRows, ∀ l < x.n, Prog x c t o pos s r l → BytesAt d (off (x.rowAt r) (8 * l)) (x.val r l).toBytes

/-- **A line's indices**: batch `t` of the claim, lanes `8 o` to `8 o + 7`, row `j` of coset `i`. -/
structure LineIx (x : RbArgs) (c : Claim) (t o i j : Nat) : Prop where
  lo : c.start ≤ t
  hi : t < c.stop
  oct : o < x.n / 8
  coset : i < x.cnt
  row : j < (x.live i).length

/-- The row that a line goes to, its address, and the address in the scratch `p` of row `j` of coset `i`. -/
def RbArgs.outRow (x : RbArgs) (t i j s : Nat) : Nat := (x.start i + j) * 2 ^ x.ls + (8 * t + s)
def RbArgs.lineAt (x : RbArgs) (t o i j s : Nat) : BitVec 64 :=
  x.rowAt (x.outRow t i j s) + BitVec.ofNat 64 (64 * o)
def RbArgs.scr (x : RbArgs) (p : BitVec 64) : BitVec 64 := p + BitVec.ofNat 64 (8 * (x.rows * 64))
def RbArgs.srcAt (x : RbArgs) (p : BitVec 64) (i j : Nat) : BitVec 64 :=
  x.scr p + BitVec.ofNat 64 (8 * ((x.live i).getD j 0 * 64))

/-- **The stage at `p`**: batch `t`, lanes `8 o` to `8 o + 7`. -/
def Staged (x : RbArgs) (p : BitVec 64) (t o : Nat) (d : DataMem) : Prop :=
  ∀ r < x.rows, ∀ l < 64, BytesAt d (off p (8 * (r * 64 + l)))
    (stageFill (rebuildGp x.p) x.msg x.nLanes t o r l).toBytes

/-- **The live rows of coset `i` in the scratch.** -/
def Baked (x : RbArgs) (p : BitVec 64) (t o i : Nat) (d : DataMem) : Prop :=
  ∀ j < (x.live i).length, ∀ s < 8, ∀ l < 8,
    BytesAt d (x.srcAt p i j + BitVec.ofNat 64 (64 * s) + BitVec.ofNat 64 (8 * l))
      (x.val (x.outRow t i j s) (8 * o + l)).toBytes

/-- **The two halves of the scratch**, at a row. -/
def Cooked (x : RbArgs) (p : BitVec 64) (t o i : Nat) (d : DataMem) : Prop := Staged x p t o d ∧ Baked x p t o i d

/-! ## The frame -/

/-- **The frame's words in the loops**: a claim's, with the lines' address `p` and the batch; a batch's; 8 lanes'; and a
coset's. -/
def restW (x : RbArgs) (m0 : MachineData) (cell p : BitVec 64) : List (Nat × BitVec 64) :=
  (48, BitVec.ofNat 64 (x.rows * 64)) :: (88, p) :: (104, x.scr p) ::
    (128, x.self + 24#64) :: (16, cell) :: proW x m0
def bodyW (x : RbArgs) (m0 : MachineData) (cell p : BitVec 64) (t : Nat) : List (Nat × BitVec 64) :=
  (56, BitVec.ofNat 64 t) :: restW x m0 cell p
def taskW (x : RbArgs) (t : Nat) : List (Nat × BitVec 64) :=
  [(120, BitVec.ofNat 64 (x.n / 8)), (136, BitVec.ofNat 64 (8 * t)), (232, BitVec.ofNat 64 (8 * t * x.n)),
    (224, BitVec.ofNat 64 ((8 * t + 1) * x.n)), (216, BitVec.ofNat 64 ((8 * t + 2) * x.n)),
    (208, BitVec.ofNat 64 ((8 * t + 3) * x.n)), (200, BitVec.ofNat 64 ((8 * t + 4) * x.n)),
    (192, BitVec.ofNat 64 ((8 * t + 5) * x.n)), (184, BitVec.ofNat 64 ((8 * t + 6) * x.n)),
    (176, BitVec.ofNat 64 ((8 * t + 7) * x.n))]
def octW (x : RbArgs) (o : Nat) : List (Nat × BitVec 64) :=
  [(80, BitVec.ofNat 64 o), (40, BitVec.ofNat 64 (64 * o)), (144, x.recAt x.cnt)]
def cosW (x : RbArgs) (i : Nat) : List (Nat × BitVec 64) :=
  [(96, x.recAt i), (256, BitVec.ofNat 64 (x.start i)), (248, BitVec.ofNat 64 (x.live i).length), (240, x.lp i)]
def octL (x : RbArgs) (m0 : MachineData) (cell p : BitVec 64) (t o : Nat) : List (Nat × BitVec 64) :=
  octW x o ++ (taskW x t ++ bodyW x m0 cell p t)
def cosL (x : RbArgs) (m0 : MachineData) (cell p : BitVec 64) (t o i : Nat) : List (Nat × BitVec 64) :=
  cosW x i ++ octL x m0 cell p t o

/-- **The slots `bs` are free**: they are in the frame, and off the slots `as`, which are in the frame too. -/
def slotsFree (as bs : List Nat) : Bool :=
  as.all (fun a => Nat.ble 8 a && Nat.ble (a + 8) 320 && bs.all fun b => Nat.ble (a + 8) b || Nat.ble (b + 8) a) &&
    bs.all fun b => Nat.ble 8 b && Nat.ble (b + 8) 320

/-! ## The state -/

/-- **What holds in the loops**, from the memory `d0` of their start: the frame's words `ws`, the borrowed scratch, and
the words written. -/
structure Loop [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (ws : List (Nat × BitVec 64)) (t o pos s : Nat)
    (m : MachineData) : Prop where
  cx : Cx D x k ka kf kr kl N0 c m0 γ m.dmem
  rsp : rspOf m = fr m0 8
  df : m.df = false
  frame : Frame ws m0 m.dmem
  scr : ScratchF m.dmem (cellOf D c) line (2 ^ 64 - 1) len
  enough : x.words ≤ 8 * len
  tok : γ.tok c.worker = lineTok line
  held : Held x c t o pos s m.dmem
  kept : Kept d0 m.dmem
  same : SameOutside d0 m.dmem (Wr1 D x c m0 γ)

/-- **At the return of line `s`'s first `memcpy`**, for row `j` of coset `i`. -/
structure RowMid [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t o i j s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + (lineW s).mid)
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0
    ((264, BitVec.ofNat 64 j) :: cosL x m0 (cellOf D c) line.1 t o i) t o (x.start i + j) s st.data
  half : Half s m0 (x.lineAt t o i j s) (x.srcAt line.1 i j + BitVec.ofNat 64 (64 * s)) (x.srcAt line.1 i j)
    (BitVec.ofNat 64 (x.start i + j)) st.data
  cooked : Cooked x line.1 t o i st.data.dmem

end

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {t o i j e ℓ : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {p : BitVec 64} {ws : List (Nat × BitVec 64)} {d0 : DataMem} {len : Nat} {pos : Nat} {m m' : MachineData}

/-! ## The frame's words -/

omit [Host] in
theorem cosL_at {cell : BitVec 64} {w : Nat × BitVec 64}
    (hw : w ∈ (264, BitVec.ofNat 64 j) :: cosL x m0 cell p t o i) : 8 ≤ w.1 ∧ w.1 + 8 ≤ 320 := by
  simp only [cosL, octL, cosW, octW, taskW, bodyW, restW, proW, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp

omit [Host] in
theorem cosL_sub {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ cosL x m0 cell p t o i) :
    w ∈ (264, BitVec.ofNat 64 j) :: cosL x m0 cell p t o i := List.mem_cons_of_mem _ hw
omit [Host] in
theorem octL_sub {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ octL x m0 cell p t o) :
    w ∈ cosL x m0 cell p t o i := List.mem_append_right _ hw
omit [Host] in
theorem taskL_sub {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ taskW x t ++ bodyW x m0 cell p t) :
    w ∈ octL x m0 cell p t o := List.mem_append_right _ hw
omit [Host] in
theorem bodyW_sub {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ bodyW x m0 cell p t) :
    w ∈ taskW x t ++ bodyW x m0 cell p t := List.mem_append_right _ hw

omit [Host] in
/-- The first word of a residue in the batch's words. -/
theorem taskW_mem (hs : ℓ < 8) : (232 - 8 * ℓ, BitVec.ofNat 64 ((8 * t + ℓ) * x.n)) ∈ taskW x t := by
  match ℓ, hs with
  | 0, _ => simp [taskW]
  | 1, _ => simp [taskW]
  | 2, _ => simp [taskW]
  | 3, _ => simp [taskW]
  | 4, _ => simp [taskW]
  | 5, _ => simp [taskW]
  | 6, _ => simp [taskW]
  | 7, _ => simp [taskW]

/-- **The frame after a walk** that writes the slots `vs` of its first region, `s` bytes below the frame: the words `nw`
more. -/
theorem leaf_frame {env : Env} {S : SState} (hm : Match env S m) (hwf : env.WFRo) {B : BitVec 64} {s : Nat}
    (hB : ∀ o, B + BitVec.ofNat 64 (s + o) = fr m0 o) (hb : env.regions[0]? = some (B, s + 328))
    {vs : List (Nat × Sym)} (ok : slotsOk (s + 328) 0 vs S = true) (F : Frame ws m0 env.mem0)
    {nw : List (Nat × BitVec 64)} (h1 : ∀ n ∈ nw, ∃ v ∈ vs, v.1 = s + n.1 ∧ v.2.eval env = n.2)
    (h2 : ∀ v ∈ vs, v.1 ≤ s ∨ ∃ n ∈ nw, v.1 = s + n.1)
    (hf : slotsFree (ws.map Prod.fst) (nw.map Prod.fst) = true) :
    Frame (nw ++ ws) m0 m.dmem ∧ Kept env.mem0 m.dmem ∧ SameOutside env.mem0 m.dmem (InRange B (s + 328)) := by
  obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm hwf hb ok
  simp only [slotsFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at hf
  obtain ⟨f1, f2⟩ := hf
  have keep : ∀ o, 8 ≤ o → o < 328 → (∀ n ∈ nw, ¬ (n.1 ≤ o ∧ o < n.1 + 8)) →
      m.dmem.get? (fr m0 o) = env.mem0.get? (fr m0 o) := fun o h8 ho hn => by
    have h := u4 (s + o) (by omega) (by omega) fun v hv hin => by
      rcases h2 v hv with h | ⟨n, hn', e⟩
      · omega
      · exact hn n hn' (by omega)
    rwa [hB] at h
  refine ⟨⟨fun w hw => ?_, fun j hj => ?_⟩, u1, u2⟩
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨v, hv, e1, e2⟩ := h1 w hw
      have := f2 _ (List.mem_map_of_mem hw)
      have h := u3 v hv (by omega)
      rwa [e1, e2, hB] at h
    · refine (F.words w hw).of_agree fun u hu => ?_
      obtain ⟨g1, g2⟩ := f1 _ (List.mem_map_of_mem hw)
      rw [fr_add]
      refine keep _ (by omega) (by omega) fun n hn hin => ?_
      have := g2 _ (List.mem_map_of_mem hn)
      omega
  · have h := keep (320 + j) (by omega) (by omega) fun n hn hin => by
      have := f2 _ (List.mem_map_of_mem hn)
      omega
    rw [← fr_add, fr_top] at h
    exact h.trans (F.ret j hj)

/-! ## The words written -/

omit [Host] in
/-- A word of a row, at its place in the rows built. -/
theorem word_in {r l u : Nat} (hl : l < x.n) (hu : u < 8) :
    InRange (x.rowAt r) (8 * x.n) (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u) := by
  rw [off, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

omit [Host] in
theorem Held.keep (h : Held x c t o pos e d) {d' : DataMem}
    (hs : ∀ r < x.outRows, c.start ≤ r % 2 ^ x.ls / 8 → ∀ l < x.n, Prog x c t o pos e r l → ∀ u < 8,
      d'.get? (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u) = d.get? (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u)) :
    Held x c t o pos e d' := fun r hr l hl hp u hu => by
  refine (hs r hr hp.1 l hl hp u ?_).trans (h r hr l hl hp u hu)
  rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hu

omit [Host] in
/-- **Progress as the same words.** -/
theorem Held.of_iff (h : Held x c t o pos e d) {t' o' pos' e' : Nat}
    (hp : ∀ r < x.outRows, ∀ l < x.n, Prog x c t' o' pos' e' r l → Prog x c t o pos e r l) :
    Held x c t' o' pos' e' d := fun r hr l hl hq => h r hr l hl (hp r hr l hl hq)

omit [Host] in
theorem prog_line (hp : Prog x c t o pos (ℓ + 1) e len) : Prog x c t o pos ℓ e len ∨
    e = pos * 2 ^ x.ls + (8 * t + ℓ) ∧ len / 8 = o := by
  unfold Prog at hp ⊢
  have h := Nat.div_add_mod' e (2 ^ x.ls)
  generalize e % 2 ^ x.ls = a at hp h ⊢
  generalize e / 2 ^ x.ls = b at hp h ⊢
  by_cases h' : a / 8 = t ∧ len / 8 = o ∧ b = pos ∧ a % 8 = ℓ
  · obtain ⟨h1, h2, rfl, h4⟩ := h'
    exact .inr ⟨by omega, h2⟩
  · exact .inl ⟨hp.1, by omega⟩

omit [Host] in
theorem prog_not (hl : ℓ < 8) (h2 : 8 * t + ℓ < 2 ^ x.ls) (hp : Prog x c t o pos ℓ (pos * 2 ^ x.ls + (8 * t + ℓ)) len) :
    len / 8 ≠ o := by
  unfold Prog at hp
  have hd := div_mod_of_lt (a := pos) h2
  rw [hd.1, hd.2] at hp
  omega

/-! ## A line's place -/

section
variable (L : LineIx x c t o i j)
include L

omit [Host] in
theorem LineIx.pos_lt (hS : x.Shape) : x.start i + j < x.subs.length := by
  have h := (hS.coset i L.coset).sub j L.row
  exact (List.getElem?_eq_some_iff.mp h).1

theorem LineIx.res_lt (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hs : ℓ < 8) : 8 * t + ℓ < 2 ^ x.ls := by
  have h1 := C.co.2.1
  rw [C.at_.tasks] at h1
  have h2 := L.hi
  have h3 := C.at_.shape.sub_dvd
  omega

theorem LineIx.row_lt (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hs : ℓ < 8) : x.outRow t i j ℓ < x.outRows := by
  have h1 := L.res_lt C hs
  have h2 := Nat.mul_le_mul_right (2 ^ x.ls) (L.pos_lt C.at_.shape)
  rw [Nat.succ_mul] at h2
  unfold RbArgs.outRow RbArgs.outRows
  omega

/-- **The line is in the claim's rows**, on whole words. -/
theorem LineIx.dst (C : Cx D x k ka kf kr kl N0 c m0 γ d) (hs : ℓ < 8) :
    (∀ q, InRange (x.lineAt t o i j ℓ) 64 q → x.W c q) ∧ (x.lineAt t o i j ℓ).toNat % 8 = 0 ∧
      (x.lineAt t o i j ℓ).toNat + 64 ≤ 2 ^ 64 := by
  have hr := L.row_lt C hs
  have ho := L.oct
  have hd := div_mod_of_lt (a := x.start i + j) (L.res_lt C hs)
  have hnw : x.out.toNat + 8 * (x.outRows * x.n) ≤ 2 ^ 64 := C.at_.outNw
  have hal := C.at_.outAl
  have hm := Nat.mul_le_mul_right x.n hr
  rw [Nat.succ_mul] at hm
  have e : (x.lineAt t o i j ℓ).toNat = x.out.toNat + 8 * (x.outRow t i j ℓ * x.n) + 64 * o := by
    unfold RbArgs.lineAt RbArgs.rowAt
    rw [ProverAsm.Runtime.add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨fun q hq => ⟨_, hr, ?_, ?_, ProverX64V3Clmul.Ntt.GatheredRun.part_in (by omega) hq⟩, by omega, by omega⟩
  · rw [show x.outRow t i j ℓ % 2 ^ x.ls = 8 * t + ℓ from hd.2]
    have := L.lo
    omega
  · rw [show x.outRow t i j ℓ % 2 ^ x.ls = 8 * t + ℓ from hd.2]
    have := L.hi
    omega

omit [Host] in
/-- **The line in the scratch**: 64 bytes of the claim's lines. -/
theorem LineIx.src (hS : x.Shape) (hs : ℓ < 8) (htok : γ.tok c.worker = lineTok line) (hle : x.words ≤ 8 * line.2) :
    (∀ u < 64, InWords (γ.tok c.worker) (x.srcAt line.1 i j + BitVec.ofNat 64 (64 * ℓ) + BitVec.ofNat 64 u)) ∧
      ∃ v, 64 * ℓ + v + 64 ≤ 64 * line.2 ∧ x.srcAt line.1 i j = line.1 + BitVec.ofNat 64 v ∧ v % 64 = 0 := by
  have hr := (hS.coset i L.coset).row _ (List.getElem_mem L.row)
  have eg : (x.live i).getD j 0 = (x.live i)[j]'L.row := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem L.row, Option.getD_some]
  have hw : x.words = x.rows * 128 := rfl
  have es : x.srcAt line.1 i j = line.1 + BitVec.ofNat 64 (8 * (x.rows * 64) + 8 * ((x.live i)[j]'L.row * 64)) := by
    unfold RbArgs.srcAt RbArgs.scr
    rw [eg, ProverAsm.Runtime.add_ofNat_add]
  refine ⟨fun u hu => lines_words htok ?_, _, ?_, es, by omega⟩
  · rw [es, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    unfold lineBytes
    omega
  · omega

end

/-- **Two lines are apart**: a word of the claim's rows that a line covers. -/
theorem line_cell (C : Cx D x k ka kf kr kl N0 c m0 γ d) (L : LineIx x c t o i j) (hs : ℓ < 8) {r l u : Nat}
    (hr : r < x.outRows) (hl : l < x.n) (hu : u < 8)
    (hin : InRange (x.lineAt t o i j ℓ) 64 (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u)) :
    r = x.outRow t i j ℓ ∧ l / 8 = o := by
  have hr' := L.row_lt C hs
  have ho := L.oct
  have hnw : x.out.toNat + 8 * (x.outRows * x.n) ≤ 2 ^ 64 := C.at_.outNw
  have hm := Nat.mul_le_mul_right x.n hr
  have hm' := Nat.mul_le_mul_right x.n hr'
  rw [Nat.succ_mul] at hm hm'
  have e : (x.lineAt t o i j ℓ).toNat = x.out.toNat + 8 * (x.outRow t i j ℓ * x.n) + 64 * o := by
    unfold RbArgs.lineAt RbArgs.rowAt
    rw [ProverAsm.Runtime.add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have e2 : (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u).toNat = x.out.toNat + 8 * (r * x.n) + 8 * l + u := by
    unfold off RbArgs.rowAt
    rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e2] at hin
  -- the word's number is that of the row by the lanes, and the lane
  obtain ⟨w, hw⟩ : ∃ w, w = r * x.n + l - x.outRow t i j ℓ * x.n := ⟨_, rfl⟩
  have hn0 := C.at_.shape.pos
  have hlt : w < x.n := by omega
  have key : x.n * r + l = x.n * x.outRow t i j ℓ + w := by
    rw [Nat.mul_comm x.n r, Nat.mul_comm x.n]
    omega
  have h1 := congrArg (· / x.n) key
  have h2 := congrArg (· % x.n) key
  simp only [Nat.mul_add_div hn0, Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlt] at h1 h2
  exact ⟨h1, by omega⟩

/-! ## A step -/

/-- **A step of the loops**: what it leaves, with the frame's words and the words written of the next state. -/
theorem Loop.next (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem fun q =>
      scratchRet m0 D.S q ∨ InWords (γ.tok c.worker) q ∨ x.W c q)
    (hr : rspOf m' = fr m0 8) (hd : m'.df = false) {ws' : List (Nat × BitVec 64)} (hF : Frame ws' m0 m'.dmem)
    {t' o' pos' e' : Nat} (hH : Held x c t' o' pos' e' m'.dmem) :
    Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws' t' o' pos' e' m' := by
  have hw : SameOutside m.dmem m'.dmem (Wr1 D x c m0 γ) := hs.mono fun q hq =>
    hq.elim wr1_stk fun hq => hq.elim wr1_tok .inl
  refine ⟨H.cx.move1 hk hw, hr, hd, hF, scratchF_congr H.scr (fun q hq => hs q fun h => ?_) fun a ha =>
    hk _ (H.scr.2.2.2.2.2.2.2.1 a ha), H.enough, H.tok, hH, fun q hq => hk q (H.kept q hq), fun q hq =>
      (hw q hq).trans (H.same q hq)⟩
  rcases h with h | h | h
  · exact H.cx.cell_stk hq h
  · exact H.cx.tok_cell h hq
  · exact (H.cx.w_off h).2.2 hq

/-- **A step that writes the claim's stack and its lines only.** -/
theorem Loop.step (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem fun q => scratchRet m0 D.S q ∨
        InWords (γ.tok c.worker) q)
    (hr : rspOf m' = fr m0 8) (hd : m'.df = false) {ws' : List (Nat × BitVec 64)} (hF : Frame ws' m0 m'.dmem) :
    Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws' t o pos e m' :=
  H.next hk (hs.mono fun q hq => hq.imp_right .inl) hr hd hF (H.held.keep fun r hr' _ l hl _ u hu => hs _ fun h => by
    have hq := H.cx.at_.outU (row_in hr' (word_in hl hu))
    exact h.elim (fun h => hq.1 (H.cx.loc h)) fun h => hq.2.2.1 (H.cx.hands _ h))

/-- **The same place, with other indices** of the words written. -/
theorem Loop.at_iff (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m) {t' o' pos' e' : Nat}
    (hp : ∀ r < x.outRows, ∀ l < x.n, Prog x c t' o' pos' e' r l → Prog x c t o pos e r l) :
    Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t' o' pos' e' m := { H with held := H.held.of_iff hp }

theorem Loop.words (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m) : x.words ≤ 8 * line.2 :=
  Nat.le_trans H.enough (Nat.mul_le_mul_left _ H.scr.2.2.2.1.2)

theorem Loop.lnw (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m) :
    line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := H.scr.2.2.2.2.2.2.1

/-- **Cooked rows survive** a step that writes no line of the scratch. -/
theorem Cooked.keep (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e m) (hi : i < x.cnt)
    (h : Cooked x line.1 t o i m.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q => scratchRet m0 D.S q ∨ x.W c q) (hlo : c.start ≤ t) (hhi : t < c.stop)
    (ho : o < x.n / 8) : Cooked x line.1 t o i m'.dmem := by
  have off : ∀ q, InWords (γ.tok c.worker) q → m'.dmem.get? q = m.dmem.get? q := fun q hq =>
    hs q fun h' => h'.elim (H.cx.tok_stk hq) fun h' => (H.cx.w_off h').2.1 hq
  have hw : x.words = x.rows * 128 := rfl
  have hwd := H.words
  refine ⟨fun r hr l hl u hu => (off _ ?_).trans (h.1 r hr l hl u hu), fun j hj s hs' l hl u hu =>
    (off _ ?_).trans (h.2 j hj s hs' l hl u hu)⟩
  · rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
    rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
    exact lines_words H.tok (ProverAsm.Runtime.inRange_ofLt (by unfold lineBytes; omega))
  · rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
    have hin := (LineIx.src ⟨hlo, hhi, ho, hi, hj⟩ H.cx.at_.shape hs' H.tok H.words).1 (8 * l + u) (by omega)
    rwa [← ProverAsm.Runtime.add_ofNat_add] at hin

end

end

#guard_axioms line_cell
#guard_axioms Loop.next

end ProverX64V3Clmul.Ntt.Rebuild
